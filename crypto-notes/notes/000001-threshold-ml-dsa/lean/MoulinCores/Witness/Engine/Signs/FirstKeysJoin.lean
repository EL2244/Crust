import MoulinCores.Witness.Engine.Signs.FirstJoin
import MoulinCores.Witness.Engine.Signs.KeysPlan

/-! # First kind on keys: the run up to the message, and a signature beside random oracles

The proof takes a constant `H`, under which each short response verifies. `Signs/Each` has the form for each `H` and each key that fit. -/
noncomputable section
namespace MoulinCores.Run.Signs.FirstKeys
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Run.First Run.First.Keyed
open SeedEngine.Specified.Witness (parties' acts_of book values)
open Run.Honest (Meet answered mem_aside)
open Signs.First (Over portsOf Like Tidy poolAt)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B : Type}
  {RB : B → Type} {chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ} {pre : Prog B RB Unit} {run : K.setup.H → K.setup.Id} {h : (z : K.hash.Raw) → K.hash.Ans z}
  {val : K.streams.short.Streams} {L : Later K} {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {key : Key}
  {α γ σ : Type}

theorem plain_bind (m : Run.First.Keyed.Code B RB L α) (k : α → Run.First.Keyed.Code B RB L γ) : plain L H T (m >>= k) = plain L H T m >>= fun a => plain L H T (k a) := by
  simp only [plain, First.plain, via_bind]
theorem plain_map (m : Run.First.Keyed.Code B RB L α) (k : α → γ) : plain L H T (k <$> m) = k <$> plain L H T m := by simp only [plain, First.plain, via_map]
theorem plain_outside (m : Prog (K.Port B) (Port.Ans RB) α) : plain L H T (outside L m) = m := by
  rw [plain, outside, First.plain_port, via_via]; simp only [via_call]; exact via_self m
theorem plain_move (x s) : plain L H T (Keyed.plain panel L ν N key x s) = (fun r => (r.1, { s with toHome := r.2 })) <$>
    First.plain H T (Run.First.turn panel N ν (portsOf K (K.barring B RB {L.label}).pass) key x s.toHome) := by
  rw [Keyed.plain, plain_map]
  refine congrArg _ ?_
  rw [plain, First.plain, via_via, via_via, First.plain]
  congr 1; funext z
  rcases z with (z | z) | z <;> rfl
theorem step_turn {g : (z : K.Port B) → σ → PMF (z.Ans RB × σ)} (x s u) : step panel L ν N H T g key (.inr x) (s, u) =
    (lawWith g (plain L H T (turn panel L ν N key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem passing : Passing K (K.barring B RB {L.label}).pass := fun z hz => by cases z <;> first | rfl | cases hz

variable (Z : Hosted K X chance pre run h val)
/-- A party that has passed reads the pool. -/
theorem peek_mem {x j n P rid out} (td : Tidy X x) (sh : P.Shape X.profile) (r₁ : x.runs j n = .passed rid out) (r₂ : x.joined j n = some (P, rid)) :
    ∃ x', Like x x' ∧ (some (poolAt h val P rid j), Z.at' x') ∈ (lawWith Z.host (K.run (.peek j n true)) (Z.at' x)).support := by
  obtain ⟨y, hy⟩ := (parties' X.profile K.intake h val Z.beside (.peek j n true) x).support_nonempty
  have A := acts_of (X := X.profile) (I := K.intake) h val sh Z.beside (H := parties' X.profile K.intake h val Z.beside) id id (fun _ => rfl)
    fun _ _ _ => (PMF.map_id _).symm
  obtain ⟨_, i, rfl⟩ := A.keep _ x ⟨x, td, rfl⟩ y hy
  have sim := A.sim (.peek j n true) x ⟨x, td, rfl⟩ (fun ⟨_, e⟩ => nomatch e)
    (fun Q e => (Option.some.inj ((congrArg (Option.map Prod.fst) r₂).symm.trans e)).symm) y hy
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 sim)
  obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 i.2
  refine ⟨y.2, ⟨y.2.hid, k, ?_⟩, ?_⟩
  · have := congrArg (SeedEngine.Keyed.Proof.dressed · y.2.hid y.2.known) e₂
    rw [← ek]; exact this
  · erw [Z.acts (.peek j n true) x td, PMF.mem_support_map_iff]
    refine ⟨y, hy, Prod.ext (e₁.trans ?_) rfl⟩
    erw [r₂, Option.bind_some, if_pos rfl, if_pos ⟨j, n, out, r₁⟩]
    exact congrArg (fun t : (F.setting ∅ C').Table => some (P.late j (Program.held j (t.src rid)))) (SeedEngine.Keyed.Proof.mix_self _)
theorem over_keys : Over panel Z (K.barring B RB {L.label}).pass ν N H T key (fun x s => lawWith (step panel L ν N H T Z.host key) (lift K x) s) (·.toHome)
    (fun m s => { m with toHome := s }) (·.pool) (·.keys = fun _ => none) True := by
  refine ⟨fun x hx m u => ?_, fun _ _ => ⟨rfl, rfl, id⟩, fun j n m x y s' P rid out td sh r₁ r₂ e => ?_⟩
  · have : Run.First.Keyed.turn (RB := RB) panel L ν N key (.inl x) m = Keyed.plain panel L ν N key x m := by cases x <;> first | rfl | cases hx
    rw [lift, ask, lawWith_call, step_turn, this, plain_move, lawWith_map, First.step_turn, PMF.map_comp, PMF.map_comp]; rfl
  obtain ⟨r, hr⟩ := (lawWith Z.host (First.plain H T (Run.First.turn panel N ν (portsOf K (K.barring B RB {L.label}).pass) key (.collect j n fun _ => {}) m.toHome))
    (Z.at' x)).support_nonempty
  have er : (r.1.1, r.1.2, r.2) = (y, s', Z.at' x) := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  obtain rfl : r = ((y, s'), Z.at' x) := Prod.ext (Prod.ext (congrArg (·.1) er) (congrArg (·.2.1) er)) (congrArg (·.2.2) er)
  have one : ((y, ({ m with toHome := s' } : Home L)), Z.at' x) ∈ (lawWith Z.host (plain L H T (Keyed.plain panel L ν N key (.collect j n fun _ => {}) m)) (Z.at' x)).support := by
    rw [plain_move]; exact mem_lawWith_map.2 ⟨_, hr, rfl⟩
  intro i
  have law : lawWith (step panel L ν N H T Z.host key) (lift K (.inr (.collect j n fun _ => {}))) (m, Z.at' x) = (lawWith Z.host
      (plain L H T (Keyed.plain panel L ν N key (.collect j n fun _ => {}) m) >>= fun r : Prop × Home L => plain L H T (if r.1 then
        outside L (K.run (.peek j n true)) >>= fun v : Option (Sets p.Party p.f → Option F.Pool) =>
          pure (r.1, ({ r.2 with pool := update r.2.pool j (update (r.2.pool j) i (v.getD fun _ => none)) } : Home L)) else pure (r.1, r.2))) (Z.at' x)).map
      fun r => (r.1.1, r.1.2, r.2) := by
    rw [lift, ask, lawWith_call, step_turn, ← plain_bind]; rfl
  by_cases hy : y
  · obtain ⟨x', lk, pk⟩ := peek_mem Z td sh r₁ r₂
    refine ⟨{ m with toHome := s', pool := update m.pool j (update (m.pool j) i (poolAt h val P rid j)) }, x', ?_, lk, rfl, id, fun l b z => ?_,
      fun _ _ => (congrFun (update_self ..) i).trans (update_self ..)⟩
    · rw [law, PMF.mem_support_map_iff]
      refine ⟨((y, _), _), mem_lawWith_seq.2 ⟨_, one, ?_⟩, rfl⟩
      dsimp only
      rw [if_pos hy, plain_bind, plain_outside]
      exact mem_lawWith_seq.2 ⟨_, pk, mem_lawWith_pure.2 rfl⟩
    · by_cases q : l = j
      · subst q; exact (congrFun (update_self ..) b).trans (update_of_ne (fun q => z ⟨hy, rfl, q⟩) ..)
      · exact congrFun (update_of_ne q ..) b
  · refine ⟨{ m with toHome := s' }, x, ?_, td.like, rfl, id, fun _ _ _ => rfl, fun _ q => (hy q).elim⟩
    rw [law, PMF.mem_support_map_iff]
    refine ⟨((y, _), _), mem_lawWith_seq.2 ⟨_, one, ?_⟩, rfl⟩
    dsimp only
    rw [if_neg hy]; exact mem_lawWith_pure.2 rfl
/-- All holders derive their keys. -/
theorem derives (two : 1 < p.N) {m : Home L} (hm : m.keys = fun _ => none) (x) :
    Meet false (lawWith (step panel L ν N H T Z.host key) ((univ : Finset p.Party).toList.forM fun j => do let _ ← ask K (.inr (.inr j))) (m, Z.at' x)) fun r =>
      ∃ ks, r.2 = ({ m with keys := ks }, Z.at' x) ∧ ∃ k : Sym2 p.Party → L.Key, ∀ j, ∃ κ, ks j = some κ ∧ ∀ i, i ≠ j → κ.1 i = k s(j, i) := by
  let v (a : Sym2 p.Party) := K.streams.lengthened (book h) (.inr (.inr (.inl a), L.label)) (val (.inr (.inr (.inl a), L.label)))
  refine (Run.Honest.Drive.forSet (Inv := fun D r => ∃ ks, r = (({ m with keys := ks } : Home L), Z.at' x) ∧ (∀ j ∉ D, ks j = none) ∧
      ∀ j ∈ D, ∃ κ, ks j = some κ ∧ ∀ i, i ≠ j → κ.1 i = L.cut (v s(j, i))) (fun D j _ _ _ hD ⟨ks, e, out, inn⟩ => ?_)
    ⟨m.keys, rfl, fun _ _ => by rw [hm], nofun⟩).mono fun _ _ ⟨ks, a, _, b⟩ => ⟨ks, a, fun x => L.cut (v x), fun j => b j (mem_univ j)⟩
  subst e
  have has (i) (hi : i ≠ j) : Has (G := F.setting ∅ C') j (.inr (.inl s(j, i))) := ⟨Sym2.mem_mk_left .., by simpa using hi.symm⟩
  let κ (i : p.Party) : L.Key := (if Has (G := F.setting ∅ C') j (.inr (.inl s(j, i))) then some (v s(j, i)) else none).elim (Classical.arbitrary _) L.cut
  have d : lawWith Z.host (L.derive j) (Z.at' x) = .pure (some κ, Z.at' x) := by
    rw [Frame.Supply.Layer.derive, lawWith_seq, Wire.Witness.Run.lawWith_each_pure _ _ _ _ fun i => Z.stream j _ _ x, PMF.pure_bind, lawWith_pure,
      if_pos ⟨two, fun i hi => (congrArg Option.isSome (if_pos (has i hi))).trans rfl⟩]
  refine Meet.seq (Φ := fun r => ∃ own, r.2 = (({ m with keys := update ks j (some (κ, own)) } : Home L), Z.at' x)) (.call ?_) fun r ⟨own, e⟩ =>
    .ret ⟨_, e, fun l z => ?_, fun l z => ?_⟩
  · rw [step_turn, Run.First.Keyed.turn, if_pos (out j hD), plain_bind, plain_outside, lawWith_seq, d, PMF.pure_bind]
    refine .map (.of_all fun r hr => ?_)
    rw [plain_bind] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    have : a.2 = Z.at' x := by
      rw [show plain L H T (sample _) = sample _ from rfl, ← bind_pure (sample _), lawWith_sample_seq, PMF.mem_support_bind_iff] at ha
      obtain ⟨_, -, ha⟩ := ha
      rw [mem_lawWith_pure.1 ha]
    rw [mem_lawWith_pure.1 hr, this]
    exact ⟨a.1, rfl⟩
  · rw [update_of_ne fun e : l = j => z (e ▸ mem_insert_self ..)]; exact out l fun e => z (mem_insert_of_mem e)
  · by_cases e : l = j
    · subst e; exact ⟨_, update_self .., fun i hi => congrArg (Option.elim · _ L.cut) (if_pos (has i hi))⟩
    · rw [update_of_ne e]; exact inn l ((mem_insert.1 z).resolve_left e)

omit Z
theorem mem_signing {g : (z : K.Port B) → σ → PMF (z.Ans RB × σ)} {P : Caller K B RB (Option Sig)} {msg u} (hk : key ∈ (ideal Stock.key).support) {r sg}
    (hr : r ∈ (lawWith (step panel L ν N H T g key) P ({}, u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msg ∈ r.2.1.base.desk.book.signed) : (True, r.2.2) ∈ (lawWith g (signing panel L ν N T P msg) u).support := by
  rw [signing, lawWith_via]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [First.plain_eq, ← lawWith_via]
  change _ ∈ (lawWith g (plain L H T _) u).support
  rw [plain_bind, show plain L H T (sample _) = sample _ from rfl, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [plain_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [plain, First.plain, via_serve, via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, plain, First.plain, via_bind, via_accepts', outer, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)

theorem signs_on (ch : Chooses) (parts : Parts) (point : Point) (later : SignsAt) {write wrap lead back z d a₀ τ ε χ} (g msg)
    (fit : Fits K X c write wrap lead back z N d a₀ τ run) (tg : Tagged panel X z.k) (hR : Wire.First.Ok F.rings panel ε) (hχ : Run.First.Honest.Zero χ) (hT : T .tagKeys = fun _ => χ)
    (two : 1 < p.N) (ground : Grounded K X chance pre run) :
    0 < chance (signing panel L d.draw N T (coordinator panel c K X write wrap lead back χ a₀ pre run g msg) msg) := by
  obtain ⟨key, hkey, o, gk, ho⟩ := exists_key
  obtain ⟨h, val, Z, all⟩ := First.ready (H := fun _ => o) (msg := msg) ch parts point fit tg hχ ground g gk ho
  obtain ⟨r, hr, e, x, V, hd, e₁, e₂, rdy, pass, kp, dg, pl⟩ := all _ T _ _ _ _ _ _ _ passing hT (over_keys (L := L) Z) {} rfl rfl
  obtain ⟨r', hr', ks, e₃, hk⟩ := derives (panel := panel) (ν := d.draw) (N := N) (H := fun _ => o) (T := T) (key := key) Z two kp x
  obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (step panel L d.draw N (fun _ => o) T Z.host key)
    (((First.after panel c key.pub msg (leadOf a₀ e)).via (First.late _ _)).via (lift K)) ({ r.2.1 with keys := ks }, Z.at' x))
  obtain ⟨sg, out⟩ := later p F panel C' c K L B RB _ N _ T _ _ key χ msg ε hd { r.2.1 with keys := ks } _ V _ fit.joined.profile fit.joined.frame tg.2.1 hR hχ hT
    fit.room.2.1 fit.room.2.2 gk.1 gk.2.1 gk.2.2 rdy ⟨hk, dg, 0, pl trivial⟩ u hu
  refine Z.pos _ ⟨_, mem_signing (T := T) (r := u) hkey (mem_lawWith_seq.2 ⟨r, by rw [lawWith_via]; exact hr, ?_⟩) (out pass) pass.2.2.2 sg⟩
  rw [e₁, show r.2 = (r.2.1, Z.at' x) from Prod.ext rfl e₂]
  exact mem_lawWith_seq.2 ⟨r', hr', e₃ ▸ hu⟩
theorem signs_of (st : Staged) (ch : Chooses) (parts : Parts) (point : Point) (later : SignsAt) : SignsKeyed := by
  intro p F panel C' K X L c write wrap lead back z N d a₀ τ run ε χ g msg T fit tg hR hχ hT two
  obtain ⟨a, b⟩ := st p F C' K X τ run (First.some_party fit.joined.profile c) fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => signs_on ch parts point later g msg fit tg hR hχ hT two (a D), fun W D l => signs_on ch parts point later g msg fit tg hR hχ hT two (b W D l)⟩

end MoulinCores.Run.Signs.FirstKeys
