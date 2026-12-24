import Model.PF.FilterB
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
set_option exponentiation.threshold 600

theorem chal_passing (E : Env) (y : Y) (h : E.pass y = true) : Passing (E.chal y) := by
  refine ⟨?_, (filter_iff' _).1 (of_decide_eq_true h)⟩
  unfold Env.chal Env.sib
  exact ⟨_, Int.ofNat_le.2 (Sig.sampleInBall_challenge _ _).2.1, (Sig.sampleInBall_challenge _ _).1⟩
theorem empty_filter (xa : Rho → Mat) :
    (unifT Sb).Pr (fun sb => decide ((univ Y).filter (Env.pass ⟨xa, sb⟩) = [])) ≤ 1 / 2 ^ 501 := empty_filter' xa
theorem y_once (p : Y → Prop) [inst : DecidablePred p] (h : ∀ a b, p a → p b → a = b) :
    (unifT Y).Pr (fun y => decide (p y)) ≤ 1 / 2 ^ 512 := by
  have e : inst = fun a => propDecidable (p a) := funext fun _ => Subsingleton.elim _ _
  subst e
  have c : card Y = 2 ^ 512 := by rw [card_fun, card_fin, card_fin]
  have a : cnt p ≤ 1 := by
    have := cnt_le_of_inj (p := p) (q := fun _ : Unit => True) (fun _ => ()) (fun _ _ => trivial) fun a b ha hb _ => h a b ha hb
    rwa [cnt_true] at this
  rw [Pr_unifT, c, Rat.natCast_pow, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 a) (inv_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg))
theorem y_point (y : Y) : (unif (univ Y)).Pr (fun y' => decide (y' = y)) ≤ 1 / 2 ^ 512 :=
  y_once (· = y) fun _ _ a b => a.trans b.symm
theorem tr_rare (pk : Bytes) : (unifT Y).Pr (fun tr => decide (pk.take 64 = bytesOf tr)) ≤ 1 / 2 ^ 512 :=
  y_once (fun tr => pk.take 64 = bytesOf tr) fun _ _ a b => bytesOf_inj (a.symm.trans b)
theorem pubs_enc (E : Env) (k : Key) (tr : Y) (h : k.pk.take 64 ≠ bytesOf tr) : (pubs E k tr).Enc where
  ch_inj μ w μ' w' e := bytesOf_inj (List.append_inj e (by rw [bytesOf_length, bytesOf_length])).1
  mu_inj m m' e := List.append_cancel_left e
  sep m μ w e := (bytesOf_inj (List.append_inj e (by rw [bytesOf_length, bytesOf_length])).1).symm
  tbl0_mu m := by
    show look [(k.pk, tr)] (bytesOf tr ++ m) = none
    have : k.pk ≠ bytesOf tr ++ m := fun e => h (by rw [e, List.take_left' (bytesOf_length tr)])
    simp only [look, this, if_false]
def Cov (α : Type) : Prop := ∃ u : List α, ∀ a, a ∈ u
theorem Cov.fin (α : Type) [FinT α] : Cov α := ⟨univ α, mem_univ⟩
theorem Cov.surj {α β : Type} (h : Cov α) (f : α → β) (hf : ∀ b, ∃ a, f a = b) : Cov β :=
  let ⟨u, hu⟩ := h
  ⟨u.map f, fun b => let ⟨a, e⟩ := hf b; List.mem_map.2 ⟨a, hu a, e⟩⟩
theorem Cov.prod {α β : Type} (h : Cov α) (h' : Cov β) : Cov (α × β) :=
  let ⟨u, hu⟩ := h; let ⟨v, hv⟩ := h'
  ⟨pairs u v, fun x => mem_pairs.2 ⟨hu x.1, hv x.2⟩⟩
theorem Cov.sum {α β : Type} (h : Cov α) (h' : Cov β) : Cov (α ⊕ β) :=
  let ⟨u, hu⟩ := h; let ⟨v, hv⟩ := h'
  ⟨u.map .inl ++ v.map .inr, fun x => match x with
    | .inl a => List.mem_append_left _ (List.mem_map.2 ⟨a, hu a, rfl⟩)
    | .inr b => List.mem_append_right _ (List.mem_map.2 ⟨b, hv b, rfl⟩)⟩
theorem Cov.option {α : Type} (h : Cov α) : Cov (Option α) :=
  let ⟨u, hu⟩ := h
  ⟨none :: u.map some, fun x => match x with
    | none => List.mem_cons_self
    | some a => List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, hu a, rfl⟩)⟩
theorem cov_I0 : Cov I0 := Cov.fin _
theorem cov_Y : Cov Y := Cov.fin _
theorem cov_W : Cov Wv := Cov.fin _
theorem cov_flags : Cov (Fin 4 → Option Unit) :=
  (Cov.fin (Fin 4 → Bool)).surj (fun g j => if g j then some () else none) fun b =>
    ⟨fun j => (b j).isSome, funext fun j => by
      show (if (b j).isSome = true then some () else none) = b j
      cases b j <;> rfl⟩
theorem cov_MO : Cov (MO I0 (Fin 4) Y) :=
  (cov_I0.sum (((Cov.fin (Fin 4)).prod cov_Y).sum (Cov.fin (Fin 4)))).surj
    (fun x => match x with | .inl i => .block i | .inr (.inl x) => .test x.1 x.2 | .inr (.inr j) => .release j)
    fun b => match b with
      | .block i => ⟨.inl i, rfl⟩ | .test j c => ⟨.inr (.inl (j, c)), rfl⟩ | .release j => ⟨.inr (.inr j), rfl⟩
theorem cov_FB : Cov FB :=
  (((cov_I0.prod cov_flags).sum (cov_W.sum ((Cov.fin FP0).sum (Cov.fin Zv).option))).option).surj
    (fun x => match x with
      | none => .no | some (.inl r) => .res r | some (.inr (.inl w)) => .w w
      | some (.inr (.inr (.inl v))) => .v v | some (.inr (.inr (.inr z))) => .z z)
    fun b => match b with
      | .no => ⟨none, rfl⟩ | .res r => ⟨some (.inl r), rfl⟩ | .w w => ⟨some (.inr (.inl w)), rfl⟩
      | .v v => ⟨some (.inr (.inr (.inl v))), rfl⟩ | .z z => ⟨some (.inr (.inr (.inr z))), rfl⟩
theorem cover_KQ : ∃ u : List P44.KQ, ∀ q, q ∈ u := (Cov.fin (Fin 21 → Fin 1280 → Fin 256)).option
theorem cover_B : ∃ u : List (FB × Y), u.Nodup ∧ ∀ a, a ∈ u :=
  let ⟨l, hl⟩ := cov_FB.prod cov_Y
  let ⟨u, hn, hu⟩ := exists_cover l
  ⟨u, hn, fun a => hu a (hl a)⟩

end E2E.PF
