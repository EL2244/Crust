import ExactSeeds.SlotSpecified.Witness.SignsSessionSeat
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
/-! # Behind the code that hands calls on, the session plays as it does alone -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
open Classical Finset Function Common Suite
open _root_.ExactSeeds.Joined.Specified.Witness.Signing.Behind
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash put)
open SeedEngine.Specified (Lots)
open Joined.Proof.Keys (oneKey)
open Setup (toAll)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {A : Mat} (H : Bytes → Out) (a : Rho × Mat) (s : Pair)
  (β : G.H → (Z.Y A).Beside) (ω : Lots (Z.Y A)) (g : (Z.low A).long.Streams) (told : Proof.Told Z A) (y : G.H → G.Wires)
/-- The parties behind the code that hands calls on. -/
abbrev behind := Common.under (oneKey (J := S.J A) H ∅ a s) (pass β ω g told y)
/-- One ask. -/
abbrev asks (x : (S.J A).Ask) : (S.J A).Caller (S.J A).Answer := call (R := (S.J A).Answers) (.inr x)
variable {H a s β ω g told y} {u : Seat Z A × (S.J A).World}
theorem behind_of {c c' : (S.J A).Calls} {f : (S.J A).Answers c' → (S.J A).Answers c × Seat Z A}
    (e : pass β ω g told y c u.1 = f <$> call (R := (S.J A).Answers) c') :
    behind H a s β ω g told y c u = (oneKey H ∅ a s c' u.2).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [behind, Common.under, e, lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- One call with one law, and what follows from its answers. -/
theorem one_call {c : (S.J A).Calls} {f : (S.J A).Answers c → Seat Z A}
    (e : pass β ω g told y c u.1 = (fun r => (r, f r)) <$> call (R := (S.J A).Answers) c) {Q : (S.J A).Answers c × Seat Z A × (S.J A).World → Prop}
    (h : ∀ r ∈ (oneKey H ∅ a s c u.2).support, Q (r.1, f r.1, r.2)) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (call c) u ∧
      ∀ r ∈ (lawWith (behind H a s β ω g told y) (call c) u).support, Q r := by
  refine ⟨.call (behind_of e), fun r hr => ?_⟩
  rw [lawWith_call, behind_of e, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact h z hz
/-- One ask for each member of a set. -/
theorem all_asks {I : Seat Z A × (S.J A).World → Prop} (P : Finset G.H) (f : G.H → (S.J A).Ask) (B : G.H → Seat Z A × (S.J A).World → Prop)
    (D : G.H → (S.J A).Answer → Seat Z A × (S.J A).World → Prop)
    (h : ∀ j ∈ P, ∀ u, I u → B j u → Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (asks (f j)) u ∧
      ∀ r ∈ (lawWith (behind H a s β ω g told y) (asks (f j)) u).support, I r.2 ∧ D j r.1 r.2 ∧
        ∀ l ≠ j, (B l u → B l r.2) ∧ ∀ o, D l o u → D l o r.2) (out : ∀ j ∉ P, ∀ u, D j .refused u) (i : I u) (b : ∀ j, B j u) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (toAll P f) u ∧
      ∀ r ∈ (lawWith (behind H a s β ω g told y) (toAll P f) u).support, I r.2 ∧ ∀ j, D j (r.1 j) r.2 :=
  Equal.each Γ.N _ B D (fun j u i b => by
    split
    · exact h j ‹_› u i b
    · exact ⟨.pure _ _, fun r hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨i, out j ‹_› _, fun _ _ => ⟨id, fun _ => id⟩⟩⟩) u i b

/-- All that is held of party j stays. -/
def Alike (j : G.H) (u u' : Seat Z A × (S.J A).World) : Prop := u'.1.2 j = u.1.2 j ∧
  u'.1.1.1.1.runs ((S.J A).holder j) = u.1.1.1.1.runs ((S.J A).holder j) ∧
  u'.1.1.1.2.runs ((S.J A).holder j) = u.1.1.1.2.runs ((S.J A).holder j) ∧ u'.2.1.1.party j = u.2.1.1.party j ∧
  u'.2.1.2.2.1.runs ((S.J A).holder j) = u.2.1.2.2.1.runs ((S.J A).holder j)
variable (P : (S.J A).E.Program)
/-- The layer follows the run of party j, which has the mark for Join, r replies, the digest d and the last message m. -/
def Follows (j : G.H) (live : Bool) (r : ℕ) (d : (S.J A).E.Dg) (m : (S.J A).E.Msg) (u : Seat Z A × (S.J A).World) : Prop :=
  (r < P.last → u.1.1.1.1.runs ((S.J A).holder j) ((u.1.2 j).getD 0 0) = some (P, r + live.toNat, m)) ∧
  ∃ t, u.1.1.1.2.runs ((S.J A).holder j) ((u.1.2 j).getD 0 0) = some t ∧ t.live = live ∧ t.len = r ∧ t.stage.now = d
/-- The party takes no string, or the layer follows its run. -/
def InStep (T : Finset G.H) (r : ℕ) (d : (S.J A).E.Dg) (j : G.H) (o : (S.J A).Answer) (u : Seat Z A × (S.J A).World) : Prop :=
  Zero P ((S.J A).holder j) o.engine.msg ∧ (j ∈ T → Away j u.2 ∨ Follows P j true r d o.engine.msg u ∧
    ∃ B L, (u.2.1.1.party j).books[0]? = some B ∧ u.2.1.2.2.1.runs ((S.J A).holder j) B.run = .live L ∧ L.req.prog = P ∧ L.view.len = r)
/-- Each run of the party is new, or waits for Join on the program. -/
def Waits (j : G.H) (u : Seat Z A × (S.J A).World) : Prop := ∀ n, u.2.1.2.2.1.runs ((S.J A).holder j) n = .unused ∨
  ∃ L, u.2.1.2.2.1.runs ((S.J A).holder j) n = .joining L ∧ L.req.prog = P ∧ L.view.len = 0
variable {P} {j : G.H} {u' : Seat Z A × (S.J A).World}
theorem Alike.follows (h : Alike j u u') {live r d m} (k : Follows P j live r d m u) : Follows P j live r d m u' := by
  unfold Follows; rw [h.1, h.2.1, h.2.2.1]; exact k
theorem Alike.step (h : Alike j u u') {T r d o} (k : InStep P T r d j o u) : InStep P T r d j o u' := by
  refine ⟨k.1, fun m => (k.2 m).imp (fun q => ?_) fun q => ⟨h.follows q.1, ?_⟩⟩
  · unfold Away Shut; rw [h.2.2.2.1, h.2.2.2.2]; exact q
  · rw [h.2.2.2.1, h.2.2.2.2]; exact q.2
theorem alike_of {i} {c : (S.J A).Ask} (e : c.party = some i) {r} (hr : r ∈ (oneKey H ∅ a s (.inr c) u.2).support) {v} (b : Beside i u.1 v)
    (k : ∀ l ≠ (S.J A).holder i, r.2.1.2.2.1.runs l = u.2.1.2.2.1.runs l) (ne : j ≠ i) : Alike j u (v, r.2) :=
  ⟨(b j ne).1, (b j ne).2.1, (b j ne).2.2, one_frame hr fun c => ne (Option.some.inj (c.symm.trans e)), k _ ((S.J A).holder.injective.ne ne)⟩
theorem first_book {J : Setup Γ G} {l l' : List J.Book} (e : l'.map (·.run) = l.map (·.run)) {B} (h : l[0]? = some B) :
    ∃ B', l'[0]? = some B' ∧ B'.run = B.run := by
  have := congrArg (·[0]?) e
  simpa [List.getElem?_map, h] using this
/-- The state after Join or a reply that the engine has answered. -/
theorem step_after {T r d next B m} {z : (S.J A).Answer × (S.J A).World} {v : Seat Z A} (b : (u.2.1.1.party j).books[0]? = some B)
    (went : Went u.2.1.2.2.1 ((S.J A).holder j) B.run next (m, z.2.1.2.2.1))
    (books : (z.2.1.1.party j).books.map (·.run) = (u.2.1.1.party j).books.map (·.run))
    (ans : m = .stop ∧ z.1 = .stopped ∨ m ≠ .stop ∧ z.1 = .batch m)
    (prog : ∀ L L', (u.2.1.2.2.1.runs ((S.J A).holder j) B.run = .joining L ∨ u.2.1.2.2.1.runs ((S.J A).holder j) B.run = .live L) → next L L' →
      L'.req.prog = P ∧ L'.view.len = r)
    (seat : m ≠ .stop → z.1 = .batch m → (r < P.last → ∃ m', m = .round m') → Follows P j true r d m.msg (v, z.2)) :
    InStep P T r d j z.1 (v, z.2) := by
  obtain ⟨B', b', run⟩ := first_book books b
  obtain ⟨e, no⟩ | ⟨L, L', L'', was, nx, now, sends⟩ := went.2
  · obtain ⟨-, e'⟩ | ⟨n, -⟩ := ans
    · rw [e']
      exact ⟨fun _ _ _ _ => rfl, fun _ => .inl (.inr fun B'' c L => by cases b'.symm.trans c; rw [run]; exact no L)⟩
    · exact absurd e n
  · obtain ⟨e, -⟩ | ⟨n, e⟩ := ans
    · exact absurd e sends.1
    obtain ⟨p, len⟩ := prog L L' was nx
    have k := seat n e (by rw [← p, ← len]; exact sends.2.2.2.2)
    rw [e]
    exact ⟨p ▸ sends.2.2.2.1, fun _ => .inr ⟨k, B', L'', b', run ▸ now, sends.2.1 ▸ p, sends.2.2.1 ▸ len⟩⟩
theorem join_step {T d m} (w : Waits P j u) (k : (u.2.1.1.party j).books = [] ∨ Follows P j false 0 d 0 u) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (asks (.join j 0 m)) u ∧
      ∀ r ∈ (lawWith (behind H a s β ω g told y) (asks (.join j 0 m)) u).support,
        InStep P T 0 d j r.1 r.2 ∧ ∀ l ≠ j, Alike l u r.2 := by
  refine one_call (pass_join ..) fun r hr => ?_
  have no (n L) : u.2.1.2.2.1.runs ((S.J A).holder j) n ≠ .live L := fun c => by
    obtain e | ⟨_, e, -⟩ := w n <;> cases e.symm.trans c
  obtain ⟨rfl, shut⟩ | ⟨B, m', b, went, books, ans⟩ := one_sends (c := fun B => .join ((S.J A).holder j) B.run m fun _ => ()) (f := fun _ m => m)
    (fun _ => rfl) (fun B _ => engine_join (no B.run) ..) hr
  · exact ⟨⟨fun _ _ _ _ => rfl, fun _ => .inl (.inl shut)⟩, fun l _ => by rw [if_pos rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  refine ⟨step_after b went books ans (fun L L' was e => ?_) fun n e round => ?_, fun l ne => alike_of rfl hr (beside_step _ _ _ _ _ _ _) went.1 ne⟩
  · subst e
    obtain c | ⟨L', c, p⟩ := w B.run <;> rcases was with was | was <;> cases c.symm.trans was
    exact p
  · obtain k | ⟨desk, t, watch, live, len, now⟩ := k
    · rw [k] at b; cases b
    simp only [e, reduceCtorEq, if_false, Setup.Answer.engine, if_neg n]
    refine ⟨fun lt => ?_, { t with live := true }, ?_, rfl, len, now⟩
    · obtain ⟨m'', rfl⟩ := round lt
      simp only [SeedEngine.Setting.Desk.sent, put_here, desk lt]; rfl
    · simp only [SeedEngine.Specified.Watch.move, put_here, watch, Option.bind_some, if_pos live]
theorem round_step {T r d o e} {h : (S.J A).E.Dg × (S.J A).E.Coins × (S.J A).E.Tail} (m : j ∈ T) (k : InStep P T r d j o u) (lt : r < P.last)
    (table : u.2.1.2.2.2 (.chain (r + 1) d e) = some h) (fill : Z.fill A P ((S.J A).holder j) (r + 1) o.engine.msg e = e) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (asks (.round j 0 e)) u ∧
      ∀ z ∈ (lawWith (behind H a s β ω g told y) (asks (.round j 0 e)) u).support,
        z.2.2.1.2.2.2 (.chain (r + 1) d e) = some h ∧ InStep P T (r + 1) h.1 j z.1 z.2 ∧ ∀ l ≠ j, Alike l u z.2 := by
  obtain ⟨e', post, eq, filled, stop, go⟩ := pass_round β ω g told y u.1 j e
  have : Nonempty (Seat Z A) := ⟨u.1⟩
  choose! v stop₁ stop₂ using stop
  have sends {z} (hz : z ∈ (oneKey H ∅ a s (.inr (.round j 0 e)) u.2).support) :=
    one_sends (c := fun B => .reply ((S.J A).holder j) B.run e ()) (f := fun _ m => m) (fun _ => rfl) (fun B _ => engine_reply ..) hz
  suffices ∃ f : (S.J A).Answer → Seat Z A, behind H a s β ω g told y (.inr (.round j 0 e)) u =
      (oneKey H ∅ a s (.inr (.round j 0 e)) u.2).map (fun z => (z.1, f z.1, z.2)) ∧ ∀ z ∈ (oneKey H ∅ a s (.inr (.round j 0 e)) u.2).support,
        InStep P T (r + 1) h.1 j z.1 (f z.1, z.2) ∧ Beside j u.1 (f z.1) by
    obtain ⟨f, law, facts⟩ := this
    refine ⟨.call law, fun z hz => ?_⟩
    rw [asks, lawWith_call, law, PMF.mem_support_map_iff] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    refine ⟨one_table hz table, (facts z hz).1, fun l ne => alike_of rfl hz (facts z hz).2 ?_ ne⟩
    obtain ⟨rfl, -⟩ | ⟨B, m', -, went, -⟩ := sends hz
    exacts [fun _ _ => rfl, went.1]
  have law (f : (S.J A).Answer → Seat Z A) (same : oneKey H ∅ a s (.inr (.round j 0 e')) u.2 = oneKey H ∅ a s (.inr (.round j 0 e)) u.2)
      (k : ∀ z ∈ (oneKey H ∅ a s (.inr (.round j 0 e)) u.2).support, lawWith (oneKey H ∅ a s) (post z.1) z.2 = .pure ((z.1, f z.1), z.2)) :
      behind H a s β ω g told y (.inr (.round j 0 e)) u = (oneKey H ∅ a s (.inr (.round j 0 e)) u.2).map fun z => (z.1, f z.1, z.2) := by
    refine ext_mean fun φ => ?_
    rw [behind, Common.under, eq, mean_map, mean_lawWith_seq, lawWith_call, same, mean_map]
    exact mean_congr _ fun z hz => by rw [k z hz, mean_pure]
  obtain away | ⟨⟨desk, t, watch, live, len, now⟩, B, L, b, run, p, l⟩ := k.2 m
  · have dead (z) (hz : z ∈ (oneKey H ∅ a s (.inr (.round j 0 e)) u.2).support) : z.1.engine = .stop ∧ Away j z.2 := by
      obtain shut | no := away
      · obtain rfl := one_shut shut hz; exact ⟨rfl, .inl shut⟩
      obtain ⟨rfl, shut⟩ | ⟨B, m', b, went, books, ans⟩ := one_sends (c := fun B => .reply ((S.J A).holder j) B.run e ()) (f := fun _ m => m)
        (P := fun _ r => r = (.stop, u.2.1.2.2.1)) (fun _ => rfl) (fun B b => by rw [engine_idle (no B b)]; rfl) hz
      · exact ⟨rfl, .inl shut⟩
      obtain ⟨B', b', run⟩ := first_book books b
      obtain ⟨c, same⟩ := Prod.mk.inj went
      obtain ⟨-, e'⟩ | ⟨n, -⟩ := ans
      · exact ⟨by rw [e']; rfl, .inr fun B'' c L => by cases b'.symm.trans c; rw [run, same]; exact no B b L⟩
      · exact absurd c n
    exact ⟨v, law v (one_away away ..) fun z hz => by rw [stop₁ _ (dead z hz).1, lawWith_pure], fun z hz =>
      ⟨⟨by rw [(dead z hz).1]; exact fun _ _ _ _ => rfl, fun _ => .inl (dead z hz).2⟩, stop₂ _ (dead z hz).1⟩⟩
  · obtain rfl : e' = e := (filled _ (desk lt)).trans fill
    let f (o : (S.J A).Answer) : Seat Z A :=
      if o.engine = .stop then v o else after u.1 j o fun t => some { t with stage.now := h.1, len := t.len + 1 }
    refine ⟨f, law f rfl fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · by_cases c : z.1.engine = .stop
      · rw [stop₁ _ c, lawWith_pure]; simp only [f, if_pos c]
      · rw [go _ t c watch live, lawWith_map, lawWith_call, len, now, one_hash]
        erw [ro_some _ (one_table hz table)]
        simp only [PMF.pure_map, f, if_neg c]
        exact PMF.pure_map ..
    · obtain ⟨rfl, shut⟩ | ⟨B', m', b', went, books, ans⟩ := sends hz
      · exact ⟨fun _ _ _ _ => rfl, fun _ => .inl (.inl shut)⟩
      cases b.symm.trans b'
      refine step_after b went books ans (fun L₁ L' was nx => ?_) fun n c round => ?_
      · rcases was with was | was <;> cases run.symm.trans was
        exact ⟨nx.1 ▸ p, nx.2.trans (by rw [l])⟩
      · simp only [f, c, Setup.Answer.engine, if_neg n, after, reduceCtorEq, if_false]
        refine ⟨fun lt' => ?_, { t with stage.now := h.1, len := t.len + 1 }, ?_, live, congrArg (· + 1) len, rfl⟩
        · obtain ⟨m'', rfl⟩ := round lt'
          simp only [SeedEngine.Setting.Desk.sent, put_here, desk lt]; rfl
        · simp only [SeedEngine.Specified.Watch.move, put_here, watch, Option.bind_some, if_pos live]
    · simp only [f]
      split
      exacts [stop₂ _ ‹_›, beside_step _ _ _ _ _ _ _]
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
