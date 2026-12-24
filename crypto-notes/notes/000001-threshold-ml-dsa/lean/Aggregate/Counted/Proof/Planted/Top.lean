import Aggregate.Counted.Proof.Planted.Last
import Aggregate.Counted.Proof.Planted.Same
import Aggregate.Counted.Proof.Top
/-! # The certificate, and the three counted claims -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Aggregate.Planted
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
open Forgers hiding cell first host last Move Reply State Log Low Ctx logAt held keysAt library check Prices Caps Player cell_made
  first_made sign_made corrupt_made hash_made hostCode hostCode_size host_sim credited ev_state ev_read ev_write ex_sign ex_keygen
  ev_blank ev_unsigned ex_request logOf asks hosts ex_check ev_pairs pick_made close_made lastCode lastCode_size last_sim
  charged program certified ends_mono played euf_eq Runs around steps Capped

open Cost.Gyre (Gap)
variable {C : Ctx} {U : ℕ}

theorem charged {Q α : Type} {R : Q → Type} [Data Q] {o₀ o₁ o₂ o₃ o₄ o : Q → Bool} {f₀ f₁ f₂ f₃ f₄ e e' b : ℕ} {φ : Q → ℕ} {out : α → ℕ}
    (hφ : ∀ x, φ x ≤ (o₀ x).toNat * f₀ + (o₁ x).toNat * f₁ + (o₂ x).toNat * f₂ + (o₃ x).toNat * f₃ + (o₄ x).toNat * f₄) :
    ∀ {p : Prog Q R α} {n₀ n₁ n₂ n₃ n₄ t m : ℕ}, p.Calls o₀ n₀ → p.Calls o₁ n₁ → p.Calls o₂ n₂ → p.Calls o₃ n₃ → p.Calls o₄ n₄ →
      Sends (fun _ => true) p t → Sends o p m → Leaves (out · ≤ b) p → Charged (fun _ => false)
        (fun x => φ x + (code x).size * e + (o x).toNat * (code x).size * e') out p (n₀ * f₀ + n₁ * f₁ + n₂ * f₂ + n₃ * f₃ + n₄ * f₄ + t * e + m * e' + b)
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => le_trans h (Nat.le_add_left _ _)
  | .draw _ _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, g, g', h => fun x _ => charged hφ (h0 x) (h1 x) (h2 x) (h3 x) (h4 x) (g x) (g' x) (h x)
  | .ask x k, n₀, n₁, n₂, n₃, n₄, t, m, ⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩, ⟨g, g₁⟩, ⟨g', g₂⟩, h => by
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le h0
    obtain ⟨n₁, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨n₂, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨n₃, rfl⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨n₄, rfl⟩ := Nat.exists_eq_add_of_le h4
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le g
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le g'
    rw [Nat.add_sub_cancel_left] at h0' h1' h2' h3' h4' g₁ g₂
    have := hφ x
    simp only [Bool.toNat_true, Nat.one_mul]
    refine (if_neg Bool.false_ne_true).mpr ⟨by ring_nf at *; omega, fun y =>
      (charged hφ (h0' y) (h1' y) (h2' y) (h3' y) (h4' y) (g₁ y) (g₂ y) (h y)).mono (by ring_nf at *; omega)⟩
def program (u : Fin U) (co cr cs cg : Code) : Reduction := ⟨(first_made U u co).code, .id, hostCode u cr cs cg, lastCode u cg⟩
theorem program_size (u : Fin U) (co cr cs cg : Code) :
    (program u co cr cs cg).size ≤ 2251 + 11 * U.size + co.size + cr.size + cs.size + 2 * cg.size := by
  have h1 : (first_made U u co).code.size ≤ _ := Sized.out
  have h2 := hostCode_size u cr cs cg; have h3 := lastCode_size u cg
  change (first_made U u co).code.size + 1 + (hostCode u cr cs cg).size + (lastCode u cg).size ≤ _; omega
theorem ends_mono {a b g : ℕ} (h : a ≤ b) : C.ends U g a ≤ C.ends U g b := by unfold Ctx.ends; gcongr
instance : ∀ x, Inj (Reply C.X U x)
  | .inl (.inl (.inl _)) => inferInstanceAs (Inj (Option C.X.Γ.Sig)) | .inl (.inl (.inr (.inl _))) => inferInstanceAs (Inj C.X.Γ.SK)
  | .inl (.inl (.inr (.inr _))) => inferInstanceAs (Inj C.X.F.Salt) | .inl (.inr _) => inferInstanceAs (Inj C.X.D.Entry)
  | .inr _ => inferInstanceAs (Inj C.X.F.proof.Out)
theorem played {I : Type} [Data I] [Inj C.Q] {W : Below C.ρ U I C.R} {co cr cs cg : Code} {m ι e₁ e₂ : ℕ}
    (hE : C.E = library C.ρ C.p) (H : Coded C W cr cs cg (m * (C.p.request + C.κ + 2 ^ 8 * m) + 2 ^ 7, e₁ * C.p.request, e₂ * C.p.request)) (u : Fin U) (hι : ι ≤ (U + 2) * (C.κ + 1))
    (opens : ∀ i, (code i).size ≤ ι → Ex C.E 0 C.J (code i) (W.opening i) (both (keysAt C U) (both (sized C.κ) (sized C.κ))) co
      ((U + 1) * (C.p.keygen + 2 ^ 8 + 2 ^ 4 * U.size) + C.p.entry + C.p.draw + 10))
    {x : Caps} {B : Player C.X U} (hB : Capped B x) :
    Runs C.ρ C.p I C.R (program u co cr cs cg) B ι C.κ (steps C.p U C.κ C.c C.s C.v C.ω m C.X.most (e₁ * x.k + e₂ * x.g) x) ∧ ∀ i, (code i).size ≤ ι →
      Close C.κ 0 ((layer W u).run B i) (around C.ρ C.p C.R (program u co cr cs cg) B i) := by
  set g := m * (C.p.request + C.κ + 2 ^ 8 * m) + 2 ^ 7
  let start := (U + 1) * (C.p.keygen + 2 ^ 8 + 2 ^ 4 * U.size) + C.p.entry + C.p.draw + 10 + C.p.bit * C.κ + (U + 1) * (2 ^ 9 + 2 ^ 5 * U.size) +
    (U + 2) * (C.κ + 1) + 2 * C.p.index
  have cert : Certified C.E 0 (program u co cr cs cg) (fun _ => false) (layer W u) C.J (credited C U) ι start ((U + 2) * (C.κ + 1))
      (fun _ => 0) (C.fare u (g, e₁ * C.p.request, e₂ * C.p.request)) fun y => C.ends U g (code y).size := ⟨
    fun i hi => ((first_made U u co).spec C I W i _ _ (opens i hi)).out.mono fun y z j ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨h1, 2 * C.p.index, ⟨1, 1, h2, by omega⟩, by omega⟩,
    fun x s t k hx => (nomatch hx),
    fun x s t k _ hS => (host_sim H u x s t k hS).mono fun y z j ⟨h1, h2⟩ => ⟨sized_le (by ring_nf; omega) h1, h2⟩,
    fun y s t k hS => last_sim H u y s t k hS⟩
  have top : start + (x.q * (C.p.sign + C.p.bit * (C.κ + 1) + 2 ^ 3 * U.size + 2 ^ 8) +
      x.r * (g + 2 * C.p.entry + 4 * C.κ + 2 ^ 8) + x.n * (C.p.draw + C.p.index * (C.v + 3) + 2 ^ 8) + x.k * (e₁ * C.p.request) +
      x.g * (C.p.draw + C.p.index * (C.v + 3) + 2 ^ 8 + e₂ * C.p.request) + x.t * (4 * C.p.index + 8) + x.m * C.p.bit + C.ends U g x.o) ≤ steps C.p U C.κ C.c C.s C.v C.ω m C.X.most (e₁ * x.k + e₂ * x.g) x := by
    unfold start g Ctx.ends Ctx.each steps; ring_nf; omega
  let : ∀ z, Data ((layer W u).V z) := fun _ => C.ρ.coins
  have : ∀ z, Nonempty ((layer W u).V z) := fun _ => C.ρ.someC
  have : ∀ z, Inj ((layer W u).V z) := fun _ => inferInstanceAs (Inj C.ρ.Coins)
  have K := cert.coded (A := B) (N := steps C.p U C.κ C.c C.s C.v C.ω m C.X.most (e₁ * x.k + e₂ * x.g) x - start) Lands.rfl
    (fun _ _ h => Inj.out (α := C.X.Place) (Prod.mk.inj h).2) (fun _ => C.law 8 _) fun i =>
      (charged (φ := C.base u (g, e₁ * C.p.request, e₂ * C.p.request)) (e := 4 * C.p.index + 8) (e' := C.p.bit)
        (f₀ := C.p.sign + C.p.bit * (C.κ + 1) + 2 ^ 3 * U.size + 2 ^ 8)
        (f₁ := g + 2 * C.p.entry + 4 * C.κ + 2 ^ 8) (f₂ := C.p.draw + C.p.index * (C.v + 3) + 2 ^ 8) (f₃ := e₁ * C.p.request)
        (f₄ := C.p.draw + C.p.index * (C.v + 3) + 2 ^ 8 + e₂ * C.p.request) (by rintro (((_ | _ | _) | _) | _) <;> simp [Ctx.base, asks])
        (hB i).1 (hB i).2.1 (hB i).2.2.1 ((hB i).2.2.2.2.2.1 u) (hB i).2.2.2.2.2.2.1 (hB i).2.2.2.1 (hB i).2.2.2.2.2.2.2
        (leaves_mono (fun _ => ends_mono) (hB i).2.2.2.2.1)).mono (by omega)
  rw [show start + (steps C.p U C.κ C.c C.s C.v C.ω m C.X.most (e₁ * x.k + e₂ * x.g) x - start) = steps C.p U C.κ C.c C.s C.v C.ω m C.X.most (e₁ * x.k + e₂ * x.g) x by omega] at K
  rw [hE] at K
  refine ⟨K.1 _ fun _ _ _ _ _ => trivial, fun i h => ?_⟩
  have := K.2 i h
  rwa [zero_mul] at this

/-! ## The parts of the roles -/
variable {v : Val} {c : Code} {b m : ℕ}
theorem ex_below {x : C.Q} (h : Ev C.E v x (sized b) c m) : Ex C.E 0 C.J v (call (R := Two C.R fun _ => C.ρ.Coins) (.inl x))
    (sized (α := C.R x) C.κ) (.comp .ask c) (m + b + C.p.request + 1) :=
  Ex.askAt (J := C.J) h ⟨fun w u => ⟨congrArg Sum.inl u.1, u.2, (C.toll _).le⟩⟩ ⟨fun _ _ => id⟩
theorem ex_keys (U : ℕ) : Ex C.E 0 C.J v (each U fun _ => inside C.X.Γ.keygen) (keysAt C U)
    (times (.num U) (.num 0) (eachBody (.comp (.box 1) (.num 0)))) (U * (C.p.keygen + 3 + 4 * U.size + 28) + wd U + 12) :=
  Ex.each (s := fun _ => _) (hk := up_all U) (h := fun _ => ex_keygen) (e := ⟨rfl⟩)
theorem own_sign {sk : C.X.Γ.SK} {x : Bytes} {a f : ℕ} {w w' : Val} (h : sized a sk w) (h' : sized b x w') :
    Ex C.E 0 C.J (pair w w') (inside (C.X.Γ.sign sk x)) (sized C.κ) (.comp (.box 2) (.pair .fst .snd))
      (C.p.sign + f + C.p.bit * (a + b + 1) + b + 20) :=
  ex_le (ex_sign (ev_coded (⟨w, 1, rfl, h, le_rfl⟩ : Ev _ (pair w w') sk _ .fst 1) (ev_snd h'))) (by omega)
theorem ev_inl {α β : Type} [Data α] [Data β] {E : Library} {x : α} (h : Ev E v x (sized b) c m) :
    Ev E v (.inl x : α ⊕ β) (sized (b + 3)) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨by rw [u.1]; rfl, size_tag (by decide) u.2⟩).le (by simp; omega)
theorem ev_inr {α β : Type} [Data α] [Data β] {E : Library} {x : β} (h : Ev E v x (sized b) c m) :
    Ev E v (.inr x : α ⊕ β) (sized (b + 3)) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨by rw [u.1]; rfl, size_tag le_rfl u.2⟩).le (by simp; omega)
theorem embed_made (u : Fin U) : Made (200 + 3 * U.size) fun c => ∀ (C : Ctx) (pk : C.X.Γ.PK) w, sized C.κ pk w →
    Ex C.E 0 C.J w (sample (unif C.ρ.Seed) >>= fun k => (each U fun _ => inside C.X.Γ.keygen) >>= fun made =>
      (fun s => (update made u (pk, (made u).2), s, k)) <$> sample (unif C.X.F.Salt)) (both (keysAt C U) (both (sized C.κ) (sized C.κ))) c
      ((U + 1) * (C.p.keygen + 2 ^ 8 + 2 ^ 4 * U.size) + C.p.entry + C.p.draw + 10) :=
  ⟨_, fun C pk w h => ex_le (ex_bind ex_seed fun k => ex_bind (ex_keys U) fun z => ex_map (ex_salt C.fits.short.2.2.2.1.2) fun s =>
      ev_both (ev_put (ev_snd z.ok).inRound (ev_place u) (ev_both (ev_id h).inRound.inRound.inRound
        (ev_right (ev_get (ev_snd z.ok).inRound (ev_place u))))) (ev_both (ev_snd s.ok) (ev_snd k.ok).inRound.inRound))
      (by simp only [wd_eq]; ring_nf; omega),
    have := sized_place u; Sized.out.trans (by
      simp only [Nat.size_zero, Nat.size_one, show Nat.size 6 = 3 from rfl, show Nat.size 7 = 3 from rfl]; omega)⟩
theorem own_made (U : ℕ) : Made (200 + U.size) fun c => ∀ (C : Ctx) w,
    Ex C.E 0 C.J w (sample (unif C.ρ.Seed) >>= fun k => (each U fun _ => inside C.X.Γ.keygen) >>= fun keys =>
      (fun s => (keys, s, k)) <$> sample (unif C.X.F.Salt)) (both (keysAt C U) (both (sized C.κ) (sized C.κ))) c
      ((U + 1) * (C.p.keygen + 2 ^ 8 + 2 ^ 4 * U.size) + C.p.entry + C.p.draw + 10) :=
  ⟨_, fun C w => ex_le (ex_bind ex_seed fun k => ex_bind (ex_keys U) fun z => ex_map (ex_salt C.fits.short.2.2.2.1.2) fun s =>
      ev_both (ev_snd z.ok).inRound (ev_both (ev_snd s.ok) (ev_snd k.ok).inRound.inRound)) (by simp only [wd_eq]; ring_nf; omega),
    Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 6 = 3 from rfl, show Nat.size 7 = 3 from rfl]; omega)⟩
theorem load_made (U : ℕ) : Made (200 + U.size) fun c => ∀ (C : Ctx) (i : Keys C.X U C.κ × C.X.F.Salt), 1 ≤ C.κ →
    Ev C.E (code i) (i.1.1, i.2, ()) (both (keysAt C U) (both (sized C.κ) (sized C.κ))) c ((U + 1) * (2 ^ 8 + 2 ^ 4 * U.size)) :=
  ⟨_, fun C i h => (ev_both (Ev.load (r := both (sized C.κ) (sized C.κ)) (c := .fst) (m := 1) (hn := up_all U)
      ⟨code i.1.1, 1, rfl, ⟨_, code_listed _, fun j => Sub.out (r := sized C.κ) _ _ ⟨rfl, i.1.2 j⟩⟩, le_rfl⟩ fun z => ev_id z.ok)
      (ev_both (⟨code i.2, 1, rfl, ⟨rfl, C.fits.short.2.2.2.1.2 _⟩, le_rfl⟩ : Ev _ _ i.2 _ .snd 1)
        (⟨num 0, 1, rfl, ⟨rfl, h⟩, le_rfl⟩ : Ev _ _ () _ (.num 0) 1))).le (by simp only [wd_eq]; ring_nf; omega),
    Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩
theorem samples_made (m : ℕ) : Made (300 + 2 * m.size) fun c => ∀ (C : Ctx) (A : Type) [Data A] (f : Fin m → Low C.ρ C.R A) w,
    (∀ j : Held (sized (wd m) : Rep (Fin m)), Ex C.E 0 C.J (pair w j.w) (f j.a) (sized C.κ) (.comp .ask (.pair .fst .snd))
      (C.κ + wd m + C.p.request + 5)) → (∀ z : Fin m → A, (code (List.ofFn z)).size ≤ C.κ) →
    Ex C.E 0 C.J w (each m f) (fun z w => sized C.κ (List.ofFn z) w) c (m * (C.p.request + C.κ + 2 ^ 8 * m) + 2 ^ 7) :=
  ⟨_, fun C A _ f w h hz => ex_le (Ex.recode (Ex.each (s := fun _ => sized C.κ) (hk := up_all m) (h := h) (e := ⟨rfl⟩)) fun z =>
      ((ev_id z.ok).written (hn := up_all m) (s := encodesMany)).as fun _ u => ⟨u.1, u.1 ▸ hz _⟩) (by
      have h1 : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
      have h2 : m * m.size ≤ m * m := Nat.mul_le_mul_left _ h1
      have h3 : m ≤ m * m := Nat.le_mul_self m
      simp only [wd_eq]; ring_nf at *; omega), Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩

/-! ## From close programs to equal advantages -/
theorem gap_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} [Data Q] [∀ x, Data (R x)] {ρ} {p p' : Prog Q R β} (u : Close ρ 0 p p')
    {h : (x : Q) → Prog Q' R' (R x)} (short : ∀ x, Leaves (fun r => (code r).size ≤ ρ) (h x)) : Gap 0 (p.via h) (p'.via h) := by
  have e (p : Prog Q R β) : p.via h = (p.serve (fun x (s : Unit) => (·, s) <$> h x) ()).bind fun r => .ret r.1 :=
    (Cost.Gyre.serve_stateless _ _ () (fun _ => rfl) _).symm
  rw [e, e]
  exact Gap.left (Cost.Gyre.Gap.served u (fun x s => Ladder.leaves_bind (fun _ v => v) (short x)) ()) _
theorem gap_serve {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {p p' : Prog Q R β} (u : Gap 0 p p')
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Gap 0 (p.serve h s) (p'.serve h s) := fun τ g t φ hφ => by
  rw [Common.lawWith_serve, Common.lawWith_serve, avg_map, avg_map]
  exact u _ _ _ _ fun _ => hφ _
theorem gap_chance {p p' : Closed Prop} (G : Gap 0 p p') : chance p' = chance p := by
  rw [← ENNReal.ofReal_zero] at G
  exact le_antisymm ((G.symm.pr le_rfl _).trans_eq (add_zero _)) ((G.pr le_rfl _).trans_eq (add_zero _))
theorem demand_eq {I E S V : Type} [Data I] [Data E] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] (make : S → V → E) {ρ}
    (short : ∀ x : E, (code x).size ≤ ρ) {p p' : Prog I (fun _ => E) Prop} (u : Close ρ 0 p p') :
    Lazy.onDemand make p' = Lazy.onDemand make p := by
  refine gap_chance (Gap.right _ fun k => Gap.left (gap_serve (gap_via u fun i => ?_) _ _) _)
  exact fun _ => short _
theorem euf_close {Γ : Scheme} [Data Γ.PK] [Data Γ.SK] [Data Γ.Sig] {κ : ℕ} (keys : Leaves (fun k => (code k).size ≤ κ) Γ.keygen)
    (signed : ∀ sk m, Leaves (fun o => (code o).size ≤ κ) (Γ.sign sk m)) {B B' : Γ.Forger (Bytes × Γ.Sig)}
    (h : ∀ pk, (code pk).size ≤ κ → Close (R' := Signs Γ) κ 0 (B pk) (B' pk)) : Γ.euf .closed B' = Γ.euf .closed B := by
  have G := gap_chance (gap_bind (f := fun k => ((B k.1).serve (Γ.oracle k.2) []).bind fun r =>
      (Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ r.1.1 ∉ r.2.map Prod.fst))
    (f' := fun k => ((B' k.1).serve (Γ.oracle k.2) []).bind fun r =>
      (Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ r.1.1 ∉ r.2.map Prod.fst))
    (fun k hk => Gap.left (Cost.Gyre.Gap.served (R := Signs Γ) (h k.1 (le_pair hk).1) (fun
      | .inl e, _ => e.elim
      | .inr m, s => Ladder.leaves_bind (fun _ u => u) (signed k.2 m)) []) _) keys)
  exact G

theorem forges : Forger := fun U u => ⟨program u (embed_made u).code (.comp .ask (.pair (.num 1) .snd)) (.comp (.draw 6) (.num 0)) (.num 0), by
    have h1 := program_size u (embed_made u).code (.comp .ask (.pair (.num 1) .snd)) (.comp (.draw 6) (.num 0)) (.num 0)
    have h2 : (embed_made u).code.size ≤ _ := Sized.out
    simp only [Code.size, Nat.size_zero, Nat.size_one, show Nat.size 6 = 3 from rfl] at h1; omega,
  fun X _ _ κ c s v ω fits role p x B hB => by
    let C : Ctx := { X, ρ := forger X, κ, c, s, v, ω, fits, role, p, Q := _, R := Signs X.Γ }
    have : Inj C.Q := inferInstanceAs (Inj (Empty ⊕ Bytes))
    have h := played (C := C) (W := forgerBelow X u) (cg := .num 0) (m := 0) (ι := κ) (e₁ := 1) (e₂ := 0) rfl ⟨fun sk m a b w w' _ h => ex_le (ex_below (C := C) (x := .inr m)
        (ev_inr (ev_snd h))) (by simp only; omega), fun l b w _ => ex_le (ex_salt fits.values.2) (by omega),
        fun β w _ => Ex.pure (h := ⟨num 0, 1, rfl, ⟨rfl, role.short.2.2.2 ()⟩, by simp only; omega⟩)⟩ u (by change κ ≤ (U + 2) * (κ + 1); ring_nf; omega)
      (fun i hi => (embed_made u).spec C i _ ⟨rfl, hi⟩) hB
    refine ⟨by simpa using h.1, .trans ?_ (same_forger u B fits.placed)⟩
    exact euf_close fits.keys fits.signed h.2⟩
open Digest.Family in
theorem tests : Tester := fun U u m => ⟨program u (own_made U).code (.comp (.box 2) (.pair .fst .snd)) (.comp (.draw 6) (.num 0))
    (samples_made m).code, by
    have h1 := program_size u (own_made U).code (.comp (.box 2) (.pair .fst .snd)) (.comp (.draw 6) (.num 0)) (samples_made m).code
    have h2 : (own_made U).code.size ≤ _ := Sized.out
    have h3 : (samples_made m).code.size ≤ _ := Sized.out
    simp only [Code.size, Nat.size_zero, show Nat.size 2 = 2 from rfl, show Nat.size 6 = 3 from rfl] at h1; omega,
  fun X q _ write good r κ c s v ω hm fits role p x B hB => by
    subst hm
    let C : Ctx := { X, ρ := tester write good r, κ, c, s, v, ω, fits, role, p, Q := _
                     R := fun _ : X.Place × Fin q.width => (Fin q.rank → RP q) × RP q }
    have : Inj X.Place := ⟨fits.short.2.1.1⟩
    have : Inj C.Q := inferInstanceAs (Inj (X.Place × Fin q.width))
    have short (z : (Fin q.rank → RP q) × RP q) : (code z).size ≤ κ :=
      (part_le (l := List.ofFn fun _ : Fin q.width => z) (List.mem_ofFn.2 ⟨r, rfl⟩)).trans (role.short.2.2.2 fun _ => z)
    have h := played (C := C) (W := testerBelow U write good r) (m := q.width) (ι := 1) (e₁ := 0) (e₂ := 0) rfl
      ⟨fun sk m a b w w' h h' => own_sign h h', fun l b w _ => ex_le (ex_salt fits.values.2) (by omega),
        fun β w hβ => (samples_made q.width).spec C _ _ w (fun j => ex_le (ex_below (C := C) (x := (β, j.a))
          (ev_coded (⟨w, 1, rfl, hβ, le_rfl⟩ : Ev _ (pair w j.w) β _ .fst 1) (ev_snd j.ok))) (by omega)) role.short.2.2.2⟩ u
      (by change 1 ≤ (U + 2) * (κ + 1); ring_nf; omega) (fun i _ => (own_made U).spec C _) hB
    refine ⟨by simpa using h.1, .trans ?_ (same_tester u B write good r fits.placed)⟩
    have K := h.2 () le_rfl
    exact congrArg₂ (fun a b : ℝ => |a - b|) (demand_eq _ short K) (demand_eq _ short K)⟩
theorem plays : Plays := fun U u => ⟨program u (load_made U).code (.comp (.box 2) (.pair .fst .snd)) (.comp .ask (.pair (.num 0) .id))
    (.comp .ask (.pair (.num 1) .id)), by
    have h1 := program_size u (load_made U).code (.comp (.box 2) (.pair .fst .snd)) (.comp .ask (.pair (.num 0) .id))
      (.comp .ask (.pair (.num 1) .id))
    have h2 : (load_made U).code.size ≤ _ := Sized.out
    simp only [Code.size, Nat.size_zero, Nat.size_one, show Nat.size 2 = 2 from rfl] at h1; omega,
  fun X V _ shown back κ c s v ω fits role undo p x B hB => by
    let C : Ctx := { X, ρ := player shown, κ, c, s, v, ω, fits, role, p, Q := _
                     R := Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry }
    have : Inj X.Place := ⟨fits.short.2.1.1⟩
    have : Inj X.F.List' := ⟨fits.codes.2.2.2.2⟩
    have : Inj C.Q := inferInstanceAs (Inj (X.F.List' ⊕ X.Place))
    have h := played (C := C) (W := playerBelow U κ shown) (m := 1) (ι := (U + 2) * (κ + 1)) (e₁ := 0) (e₂ := 1) rfl
      ⟨fun sk m a b w w' h h' => own_sign h h', fun l b w h => (ex_below (C := C) (x := .inl l) (ev_inl (ev_id h))).mono
          (fun y _ k => ⟨k.1, k.1 ▸ fits.values.2 y⟩) (by simp only; omega),
        fun β w h => ex_le (ex_below (C := C) (x := .inr β) (ev_inr (ev_id h))) (by simp only; omega)⟩ u le_rfl
      (fun i _ => Ex.pure (h := ((load_made U).spec C i (role.short.1.2 ())).le (by ring_nf; omega))) hB
    refine ⟨by simpa using h.1, .trans ?_ (same_player u B shown back κ fits.placed fits.keys undo)⟩
    refine gap_chance (Gap.right _ fun z => Gap.right _ fun y => Gap.right _ fun s₀ => Gap.left (gap_serve ?_ _ _) _)
    dsimp only
    split_ifs with e
    · refine Gap.left (gap_via (h.2 _ ?_) ?_) _
      swap
      · rintro (l | β)
        exacts [fun r => fits.short.2.2.2.1.2 r, fits.short.2.2.1.2 _]
      have h1 := (code_of_many (b := κ) ((many_code (l := List.ofFn z.2) fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact ⟨rfl, e i⟩))).2
      have h2 := fits.short.2.2.2.1.2 s₀
      rw [List.length_ofFn] at h1
      change (code (List.ofFn z.2)).size + (code s₀).size + 1 ≤ _
      ring_nf at *; omega
    · exact Gap.refl _⟩
end Aggregate.Planted
