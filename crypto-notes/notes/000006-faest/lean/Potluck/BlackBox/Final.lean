import Potluck.BlackBox.Draw
import Potluck.BlackBox.Predict
/-! For a fixed hash function, a win against the redirected oracle is a forgery. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig play)
open Single.Detach (Det)
variable {C : Ctx} {α : Type} {N : Nat} {H : Hash C.P.M} {k : C.Key} {pk : PK C.P}

theorem val_each {f : Fin N → Prog C.O α} (h : ∀ j, Any (f j)) (g) : val H (each N f) g = g (Vector.ofFn fun j => ev H (f j)) := by
  induction N with
  | zero => exact congrArg g (Vector.ext nofun)
  | succ n ih =>
    rw [each, val_bind, ih fun _ => h _, val_bind, val_det H (h _), val_pure, Vector.ofFn_succ]; rfl

theorem isFresh_iff (strong) (s : C.Signed) (msg) (σ : Signature C.P) :
    C.isFresh strong s msg σ.toBits = true ↔ ∀ x, (msg, x) ∈ s → strong = true ∧ x ≠ some σ := by
  have e (x : Option (Signature C.P)) : x.map Signature.toBits = some σ.toBits ↔ x = some σ := by
    cases x with
    | none => simp
    | some y => exact ⟨fun h => by simpa [Signature.read_toBits] using congrArg (Option.map (Signature.read C.P)) h, fun h => h ▸ rfl⟩
  simp only [Ctx.isFresh, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, e]
  exact ⟨fun h x hx => by simpa using h _ hx, fun h x hx ⟨a, b⟩ => by subst a; have := h x.2 hx; simp [this] at b⟩

def judge (strong : Bool) (pk : PK C.P) (s : C.Signed) (out : Bits × Bits) : Prog C.O Bool :=
  (C.verifyBits' pk out.1 out.2).bind fun ok => .pure (ok && C.isFresh strong s out.1 out.2)

theorem judge_ok {strong s msg} {σ : Signature C.P} (h1 : ev H (C.verify' pk msg σ) = true)
    (h2 : ∀ x, (msg, x) ∈ s → strong = true ∧ x ≠ some σ) : val H (judge strong pk s (msg, σ.toBits)) (fun b => ind (b = true)) = 1 := by
  simp only [judge, Ctx.verifyBits', Signature.parse_toBits, val_bind, val_det H (Single.Detach.det_verify ..), val_pure, h1,
    (isFresh_iff ..).2 h2]
  exact ind_true rfl

/-- The forger wins, and none of the three bad events occurs. -/
def Good (k : C.Key) (pk : PK C.P) (P : Fin N → C.Presig) (u : Fin N → C.Mu × C.Mu) (r : Single.Outcome C × Nat × Log C N) : Prop :=
  Wins k r.1 ∧ ¬ (Early (P · |>.a) r.2.2 ∨ Touch (Hidden k pk u) r.2.2) ∧ ¬ Collides r.2.2

theorem conclude_ok (hC : C.OK) (hk : C.validKey pk k = true) (hH : Grindable H) {strong} {u : Fin N → C.Mu × C.Mu}
    {T : Fin N → Parsed C} {σ₀ : Fin N → Signature C.P} {s : C.Signed} {o : Single.Outcome C} {l : Log C N}
    (inj : ∀ i j, (u i).1 = (u j).1 → i = j) (hmu : ∀ j, dig H pk (toBits (u j).1) = (T j).mu)
    (hs : ∀ e ∈ s, ∃ j, e = (toBits (u j).1, some (mask C (T j).mu (σ₀ j))))
    (hw : Wins k o) (ht : ¬ Touch (Hidden k pk u) l) (hc : ¬ Collides l)
    (hb : Booked (fun j mu => ((T j).a, some (mask C mu (σ₀ j)))) pk o.signed l)
    (hl : Event.ro ⟨.H20, C.z0 pk o.msg⟩ (H (redirect C T l ⟨.H20, C.z0 pk o.msg⟩)) ∈ l)
    (ho : o.won = (ev (fun q => H (redirect C T l q)) (C.verify' pk o.msg o.σ) && C.isFresh strong o.signed o.msg o.σ.toBits)) :
    val H (conclude C pk (fun j => toBits (u j).1) T o l) (fun out => val H (judge strong pk s out) fun b => ind (b = true)) = 1 := by
  unfold conclude
  cases hf : o.guesses.find? (C.validKey pk) with
  | some k' =>
    simp only [val_bind, val_det H (any_sign ..), val_pure]
    refine judge_ok (sign_ok hC (List.find?_some hf) hH _ _) fun x hx => ?_
    obtain ⟨j, e⟩ := hs _ hx
    have := congrArg (·.1.length) e
    have := hC.params.lam_ge
    simp only [toBits_length, List.length_nil] at *; omega
  | none =>
    replace hw : o.won = true := hw.resolve_right fun h => List.find?_eq_none.1 hf k h hk
    have e1 : dig (fun q => H (redirect C T l q)) pk o.msg = dig H pk o.msg := by
      simp only [dig]; rw [redirect_other l (q := ⟨.H20, C.z0 pk o.msg⟩) nofun]
    have e2 σ : ev (fun q => H (redirect C T l q)) (rebuild C pk σ) = ev H (rebuild C pk σ) :=
      ev_congr (fixed_rebuild ..) fun q (h : _ = _) => congrArg H (redirect_other l fun e => by rw [e] at h; cases h)
    rw [ho, Bool.and_eq_true, isFresh_iff, ev_verify, e1, last, e2, ← last, redirect] at hw
    rw [redirect_other l (q := ⟨.H20, C.z0 pk o.msg⟩) nofun] at hl
    obtain ⟨⟨v1, v2⟩, fr⟩ := hw
    simp only [val_bind, val_det H (any_parse ..), val_pure, ev_parse]
    rw [show o.σ.ctr = (mask C (dig H pk o.msg) o.σ).ctr from rfl, ← last]
    cases src : source C T (last H pk (dig H pk o.msg) (mask C (dig H pk o.msg) o.σ)) l with
    | none =>
      rw [src, Option.elim] at v2
      refine judge_ok ((ev_verify ..).2 ⟨v1, v2⟩) fun x hx => ?_
      obtain ⟨j, e⟩ := hs _ hx
      exact absurd ⟨_, _, hl, j, .h20 (by rw [(Prod.mk.inj e).1])⟩ ht
    | some j =>
      rw [src, Option.elim, last, fieldCtr_point] at v2
      obtain ⟨mu, m, e⟩ := source_some src
      rw [last] at e
      obtain ⟨p1, p2, p3, -⟩ := point_inj e
      obtain ⟨msg, a, b1, b2, b3⟩ := hb _ (mem_fins m)
      obtain rfl : msg = o.msg := Classical.byContradiction fun ne =>
        hc ⟨_, _, _, _, b1, hl, fun e => ne (Ctx.z0_inj e).2, b2.trans p3.symm⟩
      refine judge_ok ((ev_verify ..).2 ⟨v1, ?_⟩) fun x hx => ⟨(fr _ b3).1, fun ex => (fr _ b3).2 ?_⟩
      · rw [hmu, mask_mask, last, p1, p2]; exact v2
      · obtain ⟨i, e⟩ := hs _ hx
        obtain rfl := inj _ _ (toBits_injective (Prod.mk.inj e).1)
        have := congrArg (mask C (T j).mu) (Option.some.inj (ex.symm.trans (Prod.mk.inj e).2))
        rw [mask_mask, mask_mask, p3] at this
        dsimp only; rw [← this, mask_mask]

def signedOf (H : Hash C.P.M) (k : C.Key) (pk : PK C.P) (x : Dummy C) : Bits × Option (Signature C.P) :=
  (toBits x.1.1, ev H (C.finish (presigOf H k pk x.2) x.1.2))

variable [NeZero N]

theorem forger_ok (hC : C.OK) (hk : C.validKey pk k = true) (hH : Grindable H) (strong A) {v : Vector (Dummy C) N}
    (inj : ∀ i j : Fin N, v[i].1.1 = v[j].1.1 → i = j) (hmu : ∀ j : Fin N, dig H pk (toBits v[j].1.1) = v[j].1.2)
    {P : Fin N → C.Presig} (hP : ∀ j : Fin N, presigOf H k pk v[j].2 = P j) :
    ((play C (Fin N) strong A pk).simulate (purePool (P · |>.pub) (fun l q => H (redirect C (parsed P (v[·].1.2)) l q))
      fun j mu => finAt H (P j) v[j].1.2 mu) (0, [])).expect (fun r => ind (Good k pk P (v[·].1) r)) ≤
    val H (forger C N strong A pk (v.map (signedOf H k pk))) fun out =>
      val H (judge strong pk (v.map (signedOf H k pk)).toList out) fun b => ind (b = true) := by
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice fun j : Fin N => hH (P j).pub.ch2 (P j).a v[j].1.2
  have e1 (j : Fin N) : (v.map (signedOf H k pk))[j] = (toBits v[j].1.1, some (mask C v[j].1.2 (bare (P j) (x j)))) := by
    rw [Fin.getElem_fin, Vector.getElem_map, ← Fin.getElem_fin, signedOf, hP, finish_eq, ev_bind, hx, ev_pure, Option.map_some]
  generalize v.map _ = signed at e1
  have e2 (j : Fin N) : (Vector.ofFn fun j : Fin N => ev H (parse C pk signed[j].1 (orZero C signed[j].2)))[j] = parsed P (v[·].1.2) j := by
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    simp only [Fin.eta, e1, ev_parse, orZero, Option.getD_some, hmu, mask_mask, (rebuild_bare hC hk (hP j) (challenge_some (hx j)).1).2, parsed]
  simp only [forger, bind_eq, val_bind]
  rw [val_each fun _ => any_parse ..]
  generalize Vector.ofFn _ = T at e2
  rw [funext e2]
  simp only [e1, e2, finAt, hx, Option.map_some]
  rw [val, fix_pool (ro := fun l q => H (redirect C (parsed P (v[·].1.2)) l q))
    (fin := fun j mu => ((P j).a, some (mask C mu (bare (P j) (x j))))) (fun _ _ => rfl) fun j mu => by
      simp only [parsed, mask_mask, fix_pure]]
  refine expect_mono_on (play_inv (fun _ _ _ => rfl) strong A pk) fun r ⟨b, _, hl, ho⟩ =>
    ind_le_of (expect_nonneg _ fun _ => expect_nonneg _ fun _ => ind_nonneg _) fun ⟨g1, g2, g3⟩ => ?_
  rw [conclude_ok hC hk hH (u := (v[·].1)) (T := parsed P (v[·].1.2)) (σ₀ := fun j => bare (P j) (x j)) inj hmu
    (fun e he => by
      obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.1 he)
      exact ⟨⟨j, hj⟩, e1 ⟨j, hj⟩⟩) g1 (fun h => g2 (.inr h)) g3 b hl ho]
  exact Rat.le_refl

/-- Game G₂: the dummies, then the forger against the redirected oracle. -/
def moved (N : Nat) [NeZero N] (H₀ : Hash C.P.M) (strong det : Bool) (A : C.PreForger) (k : C.Key) (pk : PK C.P) : Prog C.O Prop :=
  (vec (step k pk det) N).bind fun v =>
    ((play C (Fin N) strong A pk).simulate (movedHand H₀ (fun j => presigOf H₀ k pk v[j].2) (v[·].1.2)) (0, [])).bind fun r =>
      .pure ((v.toList.map (·.1.1)).Nodup ∧ Good k pk (fun j => presigOf H₀ k pk v[j].2) (v[·].1) r)

def rmaBody (strong det : Bool) (B : RmaForger C N) (k : C.Key) (pk : PK C.P) : Prog C.O Bool :=
  (vec (signRandom C det k pk) N).bind fun s => (B pk s).bind (judge strong pk s.toList)

omit [NeZero N] in
theorem rmaGame_eq (strong det) (B : RmaForger C N) : rmaGame C strong det N B = C.keyGen.bind fun kp => rmaBody strong det B kp.1 kp.2 := by
  unfold rmaBody judge; simp only [rmaGame, bind_eq, pure_eq]

theorem all_vec' {S : Sig} {p : Prog S α} {Q : α → Prop} (h : All Q p) (n) : All (fun v => ∀ x ∈ v, Q x) (vec p n) := by
  induction n with
  | zero => exact all_pure.2 (by simp)
  | succ n ih => exact ih.bind fun v hv => h.bind fun a ha => all_pure.2 fun x hx => (Vector.mem_push.1 hx).elim (hv x) (· ▸ ha)

theorem moved_le (hC : C.OK) (hk : C.validKey pk k = true) (hH : Grindable H) (H₀ strong det A) :
    val H (moved N H₀ strong det A k pk) ind ≤
      val (merge H₀ H) (rmaBody strong det (forger C N strong A) k pk) fun b => ind (b = true) := by
  have e0 : fix H (step k pk det) = fix (merge H₀ H) (step k pk det) := by cases det <;> rfl
  replace hH : Grindable (merge H₀ H) := fun _ _ _ => by rw [challenge_merge]; exact hH ..
  simp only [moved, rmaBody, val_bind, val_pure]
  conv => lhs; simp only [val, fix_vec, e0, fix_hand H₀ H _ _ (fun l q => (redirect_same l q).1) (fun l _ => redirect_other l),
    ← presigOf_merge H₀ H]
  clear e0
  generalize merge H₀ H = H at hH
  rw [val, fix_vec, expect_vec_map (p := fix H (signRandom C det k pk)) (p' := fix H (step k pk det)) (g := signedOf H k pk) fun f => by
    rw [← val, ← val]
    simp only [signRandom, step, Ctx.sign', bind_eq, pure_eq, val_bind, val_pure, val_det H (fixed_preSign ..),
      val_det H (Single.Detach.det_finish ..), signedOf, presigOf]]
  have h1 : All (fun x : Dummy C => dig H pk (toBits x.1.1) = x.1.2) (fix H (step k pk det)) := by
    cases det
    · exact fun _ _ => rfl
    · exact fun _ => rfl
  refine expect_mono_on (all_vec' h1 N) fun v hv => ?_
  by_cases nd : (v.toList.map (·.1.1)).Nodup
  · refine Rat.le_trans (expect_mono _ fun _ => ind_mono And.right)
      (forger_ok hC hk hH strong A (fun i j e => ?_) (fun j => hv _ (Vector.getElem_mem _)) fun _ => rfl)
    exact Fin.ext ((List.Nodup.getElem_inj (hi := by simp) (hj := by simp) nd).1 (by simpa using e))
  · exact expect_le _ fun _ => by
      rw [ind_false fun h => nd h.1]; exact expect_nonneg _ fun _ => expect_nonneg _ fun _ => ind_nonneg _

end Faest.BlackBox
