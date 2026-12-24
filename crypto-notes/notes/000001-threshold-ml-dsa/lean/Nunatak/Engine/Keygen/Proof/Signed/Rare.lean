import Nunatak.Engine.Keygen.Proof.Signed.Counts
/-! # Collisions of the digest under a random oracle -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open Bind (Sent helloOf OProg Table digestOf noteAfter Checks ro_keeps)
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α β σ : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]
variable (c : Party) (code : Party → Said κ → Bytes) (pk : Party → Γ.PK) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat)
  (pt : Head Γ → Cts κ)

theorem pre_calls {dg : Digest G κ Γ} (h : ∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) (x s) :
    (pre c code pk C nm Mac F expandA dg x s).Calls (fun _ => true) (1 * x.isLeft.toNat + 301 * (isSign x).toNat + 0) := by
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact Prog.Calls.map (Prog.Calls.call_one x)
  · trivial
  · trivial
  · simp only [pre]
    split
    · trivial
    exact .ite trivial ((h ..).mono (by simp)).map
  · exact fun _ _ _ => trivial
  · simp only [pre]
    split
    · trivial
    refine .ite trivial (Prog.Calls.bind_le (a := 16 + 200) (b := 1) (Prog.Calls.bind (.ite trivial (.ite trivial ?_))
      fun _ => Bind.act_calls ..) (fun y => (Bind.digest_calls c _ (h _) ..).map) (by simp))
    exact Prog.Calls.bind_le (a := 8 * 1) (b := 8) ((Bind.arrive_heads ..).via (Bind.lans_calls Mac F _ _ i _ _ _))
      (fun _ => Prog.Calls.bind_le (a := 8 * 1) (b := 0) ((Bind.arrive_heads ..).via (Bind.lans_calls Mac F _ _ i _ _ _))
        (fun _ => trivial) le_rfl) le_rfl
  iterate 3 trivial
  simp only [pre]
  split
  exacts [trivial, .ite trivial trivial]
/-- The point of the oracle that gives the digest of an input. -/
def point (x : Input κ Γ) : Call G κ := .sha x.2.1 x.2.2 fun j => if j = 0 then pt x.1 else []
/-- The table holds each digest at its input. -/
def Tabled (s : Runs G κ Γ Yb L) (T : Table G κ) : Prop := ∀ r ∈ s,
  (∀ j g, r.note.digest j = some g → ∃ z, r.note.head j = some z ∧ T (point pt (z, r.note.roles, r.note.heard j)) = some g) ∧
    ∀ x ∈ r.note.abroad, T (point pt x.1) = some x.2
omit [Fintype Yb] [Nonempty Yb] in
theorem Tabled.keep {pt : Head Γ → Cts κ} {s : Runs G κ Γ Yb L} {T} (h : Tabled pt s T) (p : OProg G κ β) :
    ∀ y ∈ (lawWith (ro Call.law) p T).support, Tabled pt s y.2 := fun y hy r hr =>
  ⟨fun j g e => ((h r hr).1 j g e).imp fun _ a => ⟨a.1, ro_keeps p a.2 y hy⟩, fun x hx => ro_keeps p ((h r hr).2 x hx) y hy⟩
theorem pre_tabled (x) (s : Runs G κ Γ Yb L) (T) (h : Tabled pt s T) :
    ∀ y ∈ (lawWith (ro Call.law) (pre c code pk C nm Mac F expandA (byOracle pt) x s) T).support, Tabled pt y.1.2.2 y.2 := by
  intro y hy
  have k := h.keep _ y hy
  rcases x with x | i | ⟨i, m | ⟨n, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact k
  · obtain rfl := mem_lawWith_pure.1 hy; exact h
  · obtain rfl := mem_lawWith_pure.1 hy; exact h
  · simp only [pre] at hy k
    split at hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    next r e =>
    split at hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    refine fun u hu => (List.mem_or_eq_of_mem_set hu).elim (k u) fun a => ?_
    have old := k r (List.mem_of_getElem? e)
    rw [byOracle, lawWith_call] at hv
    subst a
    refine ⟨old.1, fun z hz => (List.mem_cons.1 hz).elim (fun b => ?_) (old.2 z)⟩
    rw [b]
    exact (congrFun (mem_ro _ hv).1 _).trans (update_self ..)
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
    refine fun r hr => (List.mem_append.1 hr).elim (k r) fun a => ?_
    rw [List.mem_singleton.1 a]
    exact ⟨nofun, nofun⟩
  rotate_left
  iterate 3 obtain rfl := mem_lawWith_pure.1 hy; exact h
  · simp only [pre] at hy
    split at hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    next r e =>
    split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
    · exact h
    · refine fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun a => ?_
      rw [a]
      exact h r (List.mem_of_getElem? e)
  simp only [pre] at hy
  split at hy
  · obtain rfl := mem_lawWith_pure.1 hy; exact h
  next r e =>
  split at hy
  · obtain rfl := mem_lawWith_pure.1 hy; exact h
  obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hy
  have k := (h.keep _ a ha).keep _ b hb
  refine fun u hu => (List.mem_or_eq_of_mem_set hu).elim (k u) fun x => ?_
  subst x
  refine ⟨fun j g hg => ?_, (k r (List.mem_of_getElem? e)).2⟩
  have old := (k r (List.mem_of_getElem? e)).1 j g
  by_cases one : (r.run.party i).stage = 1
  swap
  · obtain ⟨e₁, e₂, e₃⟩ := Bind.noteAfter_late c bad peer (srcOf c s i msg (Ok c code pk r i d msg)) a.1.1 i one
      (Checks c (s.map Run.base) r.base i d (srcOf c s i msg (Ok c code pk r i d msg))) r.note.toNote b.1
    obtain ⟨z, hz⟩ := old ((congrFun e₃ j).symm.trans hg)
    refine ⟨z, (congrFun (if_neg one) j).trans hz.1, ?_⟩
    show b.2 (point pt (z, (noteAfter c i bad peer _ a.1.1 (r.run.party i).stage _ r.note.toNote b.1).roles,
      (noteAfter c i bad peer _ a.1.1 (r.run.party i).stage _ r.note.toNote b.1).heard j)) = some g
    rw [e₁, e₂]
    exact hz.2
  have note : (nextRun c code pk s r i bad peer ik d msg a.1 b.1).note.toNote = { r.note.toNote with
      peer := update r.note.peer i peer, heard := update r.note.heard i (Bind.hears c i bad peer r.note.toNote),
      digest := update r.note.digest i b.1 } := if_pos one
  have head : (nextRun c code pk s r i bad peer ik d msg a.1 b.1).note.head = update r.note.head i (some (false, update pk c ik)) :=
    if_pos one
  rw [note] at hg ⊢
  rw [head]
  dsimp only at hg ⊢
  by_cases x : j = i
  swap
  · rw [update_of_ne x] at hg
    have e : update r.note.heard i (Bind.hears c i bad peer r.note.toNote) j = r.note.heard j := update_of_ne x _ _
    rw [e, show update r.note.head i (some (false, update pk c ik)) j = r.note.head j from update_of_ne x _ _]
    exact old hg
  subst x
  rw [update_self] at hg
  have e : update r.note.heard j (Bind.hears c j bad peer r.note.toNote) j = Bind.hears c j bad peer r.note.toNote := update_self ..
  rw [e]
  unfold digestOf at hb
  split at hb
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hb
    rw [byOracle, lawWith_call] at hv
    exact ⟨_, update_self .., (congrFun (mem_ro _ hv).1 _).trans ((update_self ..).trans hg)⟩
  · obtain rfl := mem_lawWith_pure.1 hb; cases hg
theorem birthday : Birthday := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code pt α B d q h inj hd hq
  replace hd : B.Calls isSign d := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h) hd
  rw [chance]
  refine Env.pr_le_ofReal _ (by positivity) ?_
  generalize hp' : play c code C nm Mac F expandA (byOracle pt) B = p
  rw [play_eq c C nm Mac F expandA _ h] at hp'
  have hp : p.Calls (fun _ => true) (q + 301 * d) := by
    rw [← hp']
    refine Prog.Calls.bind_le (keys_calls c _) (fun ks => Bind.serve_budget (fun _ => 0) (fun x s => ⟨0, le_rfl, Prog.Calls.bind_le (b := 0)
      (pre_calls c code _ C nm Mac F expandA (fun _ _ _ => Prog.Calls.call_one _) x s) (fun y => Prog.Calls.map ?_) le_rfl,
      leaves_all (fun _ => le_rfl) _⟩) hq hd []) (by omega)
    cases y.1
    exacts [trivial, shut_calls ..]
  have tb : ∀ y ∈ (lawWith (ro Call.law) p fun _ => none).support, Tabled pt y.1.2 y.2 := by
    intro y hy
    rw [← hp'] at hy
    obtain ⟨ks, -, hy⟩ := mem_lawWith_seq.1 hy
    refine lawWith_serve_inv (Inv := Tabled pt) (fun x s T t y hy => ?_) B (s := []) (t := ks.2) nofun y hy
    obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hy
    exact (pre_tabled c code _ C nm Mac F expandA pt x s T t a ha).keep _ b hb
  let f : (z : Call G κ) → z.Reply → Str64 ⊕ Call G κ := fun | .sha .., v => .inl v | z, _ => .inr z
  have b := ro_birthday Call.law f (γ := (2 ^ 512)⁻¹) (fun x z w ne => ?_) p (s₀ := 0) hp.law (fun _ => none)
    (by simp [Tab.size, Tab.dom])
  · have e : (Env.random Call.law).law ((fun y => Collides (y.2.map Run.note)) <$> p) True =
        mean (lawWith (ro Call.law) p fun _ => none) fun r => ind (Collides (r.1.2.map Run.note)) := by
      rw [Env.law_true]
      exact (mean_pure _ _).trans (mean_lawWith_map ..)
    refine e.trans_le ((mean_mono _ fun y hy => ind_mono ?_).trans (b.trans_eq ?_))
    · rintro ⟨_, hn, i, g, e, _, hn', ne⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hn'
      obtain ⟨z, hd, hz⟩ := (tb y hy r hr).1 i g e
      have apart {x x' : Input κ Γ} (a : (point pt x : Call G κ) = point pt x') : x = x' := by
        obtain ⟨x₁, x₂, x₃⟩ := Call.sha.inj a
        exact Prod.ext (inj (congrFun x₃ 0)) (Prod.ext x₁ x₂)
      rcases ne with ⟨i', e', ne⟩ | ⟨x, hx, rfl, ne⟩
      · obtain ⟨z', hd', hz'⟩ := (tb y hy r' hr').1 i' g e'
        refine ⟨point pt _, point pt _, g, g, fun x => ne ?_, hz, hz', rfl⟩
        obtain ⟨x₁, x₂⟩ := Prod.mk.inj (apart x)
        rw [hd, hd', x₁, x₂]
      · exact ⟨point pt _, point pt _, x.2, x.2, fun a => ne (hd.trans (congrArg (some ·.1) (apart a))), hz, (tb y hy r' hr').2 x hx, rfl⟩
    · rw [ind_neg (by rintro ⟨_, _, _, _, _, e, _⟩; cases e), zero_add, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, Nat.cast_zero, zero_add,
        ← mul_assoc, ← sq, div_eq_mul_inv]
      congr 2
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  · cases x
    case sha =>
      refine (mean_ind_mem_le (unif Str64) (ε := (2 ^ 512)⁻¹) (fun a => by rw [unif_apply, Bind.card_bits]) {v | Sum.inl v = f z w} 1 ?_).trans
        (by simp)
      exact Set.encard_le_one_iff.2 fun a b x y => Sum.inl.inj (x.trans y.symm)
    all_goals
      refine (mean_le _ fun v _ => (ind_neg fun e => ?_).le).trans zero_le
      cases z <;> first | exact ne (Sum.inr.inj e) | cases e
end Nunatak.Engine.Keygen.Signed
