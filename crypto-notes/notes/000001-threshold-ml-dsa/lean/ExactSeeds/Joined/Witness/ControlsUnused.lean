import ExactSeeds.Joined.Proof.UsableSweep
import ExactSeeds.Prep.Proof.RulesBuilt
import ExactSeeds.Shares.Proof.SumsShares
import SeedEngine.Proof.PlainWires
/-! # Control: what gives no output must be closed at the pass

A part that stays short has the value zero, and on the real engine each party holds the point zero on it. The parties refuse a run on
an attempt that gave no output. Parties that leave out the closes at a pass take such a run, and its response is `c s₁`. The statements
are on single steps and states, and no whole run is played. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup Proof
open Shares (Engine Wire)
open Shares.Engine (Seen front memory wires)
open Protocol (Local MayStart)
open Prep.Design (program seen outWire)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_settle)
open scoped BigOperators

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
  (streams : J.State → G.H → G.Streams)

/-! ## The run is refused, and without the closes it is taken -/

/-- The pass of `Setup.ends` without the closes and drops. -/
def endsKeeping (st : J.State) (i : G.H) (b : ℕ) (B : J.Book) (o : J.E.Result) : J.Code J.State := do
  let p := st.party i
  let mind ← Prod.snd <$> rules H C a s i p.mem.reqs (.verdict i b true) p.mind
  pure (st.put i { p with mind := mind, books := p.books.set b { B with out := some o } })

variable {H C a s streams} {st : J.State} {i : G.H}
theorem run_refused {r : G.Named} {r' : RunReq Γ.N} (e : own (st.party i).books r = some r') {x : Name} (hx : x ∈ r'.attempts)
    (shut : (st.party i).mind.ready x = false) : Leaves (·.1 = .refused) (host H C a s streams (.inr (.run i r)) st) := by
  simp only [host, e, Option.elim_some, acts, front]
  refine leaves_map (P := fun y => y.1 = .refused) ?_ fun y h => by rw [h]; rfl
  refine (Classical.em _).elim (fun d => (congrArg _ (if_pos d)).mpr ?_) fun d => (congrArg _ (if_neg d)).mpr rfl
  refine leaves_bind (rules_start r') ?_
  rintro ⟨o, p⟩ (⟨-, -, m, -⟩ | ⟨rfl, -⟩)
  · have := m.2.2.2.2.2.2.2.2.1 x hx
    simp [alone, shut] at this
  · rfl
theorem start_done {reqs p} {r : RunReq Γ.N} (hi : i ∉ C) (m : MayStart Γ (alone reqs p) i r) :
    Leaves (·.1 = .done) (rules (J := J) H C a s i reqs (.start i r) p) := by
  simp only [rules, memory]
  refine (congrArg (fun q => Leaves _ (_ <$> q)) (if_pos ⟨hi, m⟩)).mpr ?_
  refine leaves_map (P := fun y => y.1 = .done) ?_ fun y h => h
  refine (Classical.em _).elim (fun d => (congrArg _ (if_pos d)).mpr ?_) fun d => (congrArg _ (if_neg d)).mpr rfl
  exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl
theorem run_taken {r : G.Named} {r' : RunReq Γ.N} (e : own (st.party i).books r = some r') (hi : i ∉ C)
    (caps : r'.attempts.length ≤ G.most ∧ r'.gates.length ≤ G.most ∧ ∀ y ∈ r'.attempts ++ r'.gates, y.2 < 2 ^ 16)
    (m : MayStart Γ (alone (st.party i).mem.reqs (st.party i).mind) i r') :
    Leaves (·.1 ≠ .refused) (host H C a s streams (.inr (.run i r)) st) := by
  simp only [host, e, Option.elim_some, acts, front, if_pos caps]
  refine leaves_map (P := fun y => (∃ m, y.1 = .macs m) ∨ ∃ m, y.1 = .sent m) ?_ fun y h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact fun c => nomatch c
  refine leaves_bind (start_done hi m) ?_
  rintro ⟨o, p⟩ rfl
  refine leaves_then fun g => ?_
  split_ifs
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]

/-- **The closes at a pass decide.** An honest party passes batch `b`, whose attempt `n` gives no output. A request names this attempt and
a gate of the batch, and fits the profile. After `ends` the party refuses it, and after `endsKeeping` it takes it, on all answers. -/
theorem unused_decides {b n g : ℕ} {B : J.Book} (o : J.E.Result) (hi : i ∉ C) (w : (st.party i).mind.joined b = some true)
    (e : (st.party i).books[b]? = some B) (hn : n < B.req.attempts.length) (hg : g < B.req.gates)
    (short : ¬ J.gives B.x o.shown .low n) {r : G.Named} {msg O S}
    (named : own ((st.party i).books.set b { B with out := some o }) r = some ⟨msg, O, S, [(b, n)], [(b, g)], false⟩)
    (sets : i ∈ O ∧ #O = Γ.T ∧ S ⊆ O ∧ #S = Γ.approvers ∧ O ⊆ B.req.prep ∧ B.req.online = if Γ.fixed then some O else none)
    (approved : i ∈ S → msg ∈ (st.party i).mind.approves) (caps : 1 ≤ G.most ∧ n < 2 ^ 16 ∧ g < 2 ^ 16) :
    Leaves (·.1 = .refused) (ends H C a s st i b B (some o) >>= fun y => host H C a s streams (.inr (.run i r)) y.2) ∧
    Leaves (·.1 ≠ .refused) (endsKeeping H C a s st i b B o >>= host H C a s streams (.inr (.run i r))) := by
  have l : b < (st.party i).books.length := (List.getElem?_eq_some_iff.1 e).1
  constructor
  · rw [ends_eq _ w e, pure_bind]
    refine run_refused (r' := ⟨msg, O, S, [(b, n)], [(b, g)], false⟩) (by simpa [State.put] using named)
      (List.mem_singleton_self _) (Bool.eq_false_iff.2 fun c => short (unused_ready (i := i) (b := b) (p := (st.party i).mind) hn ?_))
    simpa [State.put, ended, hi] using c
  · unfold endsKeeping
    simp only []
    rw [rules_verdict (r := B.req) _ (by simp [Party.mem, e]), if_pos ⟨hi, w⟩]
    simp only [map_pure, pure_bind, bind_assoc]
    refine run_taken (r' := ⟨msg, O, S, [(b, n)], [(b, g)], false⟩) (by simpa [State.put] using named) hi
      ⟨caps.1, caps.1, by simpa using caps.2⟩ ⟨sets.1, sets.2.1, sets.2.2.1, sets.2.2.2.1, by simp, by simp, by simp, by simp, ?_, ?_,
        ⟨B.req.prep, sets.2.2.2.2.1, ?_⟩, ?_, by simp⟩
    · simp [alone, State.put, Local.verdict, hn]
    · simp [alone, State.put, Local.verdict, hg, Protocol.newOf, Protocol.partsOf]
    · simp [alone, State.put, Party.mem, Protocol.State.From, l, sets.2.2.2.2.2]
    · simpa [alone, State.put, Local.verdict] using approved

/-! ## The points on such parts are zero, and the response is `c s₁` -/

theorem seen_showing (y : J.D.Order) (j e got) : seen y ((program y).showing j e got) = seen y e := by
  rw [← Prep.Proof.Rules.seen_pub y e]
  refine congrArg (seen y) (funext fun p => ?_)
  have loose (S φ o) : (program y).role p ≠ .loose S φ o := by
    cases p <;> simp only [program, Prep.Design.role] <;> (try split_ifs) <;> exact fun c => nomatch c
  unfold SeedEngine.Setting.Program.showing
  split
  · rename_i h; exact (loose _ _ _ h).elim
  · rename_i h; exact (loose _ _ _ h).elim
  · rfl
/-- On the real engine, the point of a party on a new part that gives no output is zero, for all streams and replies. -/
theorem part_zero {x : J.E.Name} {L : J.E.Live} (e : J.X.parse x = some L.req) (got : J.π.get L.req.prog ≠ none) (t : J.E.Table)
    (j : J.E.H) (fresh : Bool) (n : Fin J.D.n) (k : Fin 768)
    (short : ¬ J.gives x (L.result t j).shown (if fresh then .fresh else .kept) n) :
    ((L.result t j).held .large (.part fresh n k)).elim 0 (·.point) = 0 := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 got
  have p : L.req.prog = program y := (J.π.ok _ _ hy).2.symm
  simp only [Setup.gives, e, Option.elim_some, Prep.Design.Picker.reading, hy] at short
  simp only [SeedEngine.Setting.Live.result, p, seen_showing] at short ⊢
  have form : ∀ w ∈ outWire y .large (.part fresh n k), ∃ w', w = Prep.Design.given y (if fresh then .fresh else .kept) n w' := by
    intro w hw
    cases fresh <;> simp only [outWire, Option.mem_def] at hw <;> (try split_ifs at hw) <;> cases hw <;> exact ⟨_, rfl⟩
  show (((outWire y .large (.part fresh n k)).map _).map _).elim 0 _ = _
  cases hw : outWire y .large (.part fresh n k) with
  | none => rfl
  | some w =>
    obtain ⟨w', rfl⟩ := form w hw
    simp only [Option.map_some, Option.elim_some, Prep.Design.given, SeedEngine.Proof.Plain.wire_map, if_neg short]
    exact zero_mul _
/-- Book `b` holds a result of the real engine, in which both parts of attempt `n` are new and give no output. -/
def Short (books : List J.Book) (b n : ℕ) : Prop := ∃ B ∈ books[b]?, ∃ (L : J.E.Live) (t : J.E.Table) (j : J.E.H) (u v : ℕ),
  J.X.parse B.x = some L.req ∧ J.π.get L.req.prog ≠ none ∧ B.out = some (L.result t j) ∧
  B.req.attempts[n]? = some ((b, u), (b, v)) ∧ ¬ J.gives B.x (L.result t j).shown .kept u ∧ ¬ J.gives B.x (L.result t j).shown .fresh v
theorem response_key {j : G.H} {x : RunReq Γ.N} {m b n : ℕ} (at' : x.attempts[m]? = some (b, n)) (h : Short (st.party j).books b n)
    (c : Chal) (k) : st.response a s j x m c k = scale c (fun l => st.points a s j .long (.key₁ l)) k := by
  obtain ⟨B, hB, L, t, l, u, v, e, got, out, parts, su, sv⟩ := h
  have hB' : (st.party j).books[b]? = some B := hB
  simp only [State.response, Seen.line, Seen.nonce, Engine.Mem.first, at', Option.bind_some, Party.mem, List.getElem?_map, hB',
    Option.map_some, parts, Option.getD_some]
  refine (congrArg (· + _) ?_).trans (zero_add _)
  have zero : J.into .long 0 = 0 := map_zero J.D.toQ.symm
  split_ifs
  · simp only [State.points, Setup.points, Wire.batch, hB', Option.bind_some, out, Option.elim_some, spread, address, Setup.below]
    split_ifs with d
    · exact (congrArg (J.into .long) (part_zero e got t l false ⟨u, d⟩ _ su)).trans zero
    · rfl
  · simp only [State.points, Setup.points, Wire.batch, hB', Option.bind_some, out, Option.elim_some, spread, address, Setup.below]
    split_ifs with d d'
    · exact (congrArg (J.into .long) (part_zero e got t l true ⟨v, d⟩ _ sv)).trans zero
    · rfl
    · rfl
    · rfl
/-- **The response on short parts is `c s₁`.** Let more than `f` parties each hold a result of the real engine in which both parts of the
attempt at position `m` of their request are new and give no output. Then their points on the response fix the value `c s₁`, which a
release would show. -/
theorem short_shows (valid : G.Valid) (P : Finset G.H) (many : Γ.f < #P) (x : G.H → RunReq Γ.N) (m : ℕ)
    (h : ∀ j ∈ P, ∃ b n, (x j).attempts[m]? = some (b, n) ∧ Short (st.party j).books b n) (c : Chal) (k) :
    ∑ j ∈ P, G.ptsQ.weight 0 P j * st.response a s j (x j) m c k = scale c (modq s.1) k := by
  let point (l) (j : G.H) : Fq := st.points a s j .long (.key₁ l)
  have shared (l) : G.ptsQ.Shares 0 Set.univ Γ.f (point l) (modq s.1 l) :=
    G.plus.2 ▸ SeedEngine.Points.shares_fill (valid.zero .long) _ G.plus.1 _ _
  rw [sum_congr rfl fun j hj => by obtain ⟨b, n, e, sh⟩ := h j hj; rw [response_key e sh]]
  exact (Shares.Proof.shares_scale shared c k).interpolate (Set.subset_univ _) many
/-- **Short parts occur.** For each input with an order, the result on replies that are all zero has no part that gives output. -/
theorem short_met {x : J.E.Name} {z : J.E.Request} (e : J.X.parse x = some z) (got : J.π.get z.prog ≠ none) (rid : J.E.Dg)
    (r : BatchReq Γ.N) {n u v : ℕ} (parts : r.attempts[n]? = some ((0, u), (0, v))) :
    ∃ o, Short [(⟨x, 1, rid, r, some o⟩ : J.Book)] 0 n := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 got
  have p : z.prog = program y := (J.π.ok _ _ hy).2.symm
  let L : J.E.Live := ⟨z, (), fun _ _ => none, 0, 0, ⟨rid, []⟩, 0, fun _ => none⟩
  let j : J.E.H := y.further ⟨0, Nat.pos_of_ne_zero fun c => by have := ((J.π.ok _ _ hy).1.fits.1 .nonce); have := J.D.pos.1; omega⟩
  have top : (seen y ((program y).replies [])).top = fun _ => 0 := by
    funext l
    have : ∀ w, Prep.Design.bits (m := 3) w (fun _ => 0) = 0 := fun w => by simp [Prep.Design.bits, Lines.num]
    simp only [seen, Prep.Design.decode, Prep.Design.at', Prep.Design.pub, SeedEngine.Setting.Program.replies,
      SeedEngine.Setting.Program.reply, SeedEngine.Setting.Seen.step]
    split_ifs
    · simpa using this 3
    · rfl
  have none (P : Part) (hP : P ≠ .low) (k) : ¬ J.gives x (L.result (Classical.arbitrary _) j).shown P k := by
    simp only [Setup.gives, e, Option.elim_some, Prep.Design.Picker.reading, hy, SeedEngine.Setting.Live.result, L]
    rw [p, seen_showing]
    intro g
    refine g.1.2.2 hP 0 (by cases P <;> decide) ?_
    show Batch.lineAt _ _ (seen y ((program y).replies [])).top _ _ _ = _
    simp [top, Batch.lineAt, Batch.pick]
  exact ⟨_, _, rfl, L, _, j, u, v, e, got, rfl, parts, none _ (by decide) _, none _ (by decide) _⟩
end ExactSeeds.Joined.Witness
