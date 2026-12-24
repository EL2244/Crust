import Sylvanite.Proof.Math.Final.ClientLim
/-! Key soundness and binding against adversaries that also run sessions. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type} (S : Scheme Q R Leak)

theorem qbound_clients {cL cB cF} (hc : S.ClientCosts cL cB cF) (lim q s) :
    (S.clients lim q s).QBound (cL * Cli.wLoad q + cB * Cli.wStart q + cF * Cli.wFinish q) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;>
    simp only [clients, Cli.wLoad, Cli.wStart, Cli.wFinish, mul_one, mul_zero, add_zero, zero_add]
  · exact (hc.validate ..).bind (m := 0) fun _ => .pure ..
  · split_ifs
    · exact (hc.stored ..).bind (m := 0) fun _ => .pure ..
    · exact .pure ..
  · split
    · exact (hc.blind ..).bind (m := 0) fun _ => .pure ..
    · exact .pure ..
  · split
    · split_ifs
      · exact .pure ..
      · exact (hc.finalize ..).bind (m := 0) fun _ => .pure ..
    · exact .pure ..

theorem envBound_loader {cL cB cF} (hc : S.ClientCosts cL cB cF) {A : Env M Leak α} {qH qL qS qF}
    (h : EnvBound A qH qL qS qF) (lim s) :
    EnvBound (wrap (S.loader lim) A s) (qH + cL * qL + cB * qS + cF * qF) qL 0 0 := by
  have c : ∀ (w v : Cli (List Bytes) → ℕ), (∀ l, w (.load l) ≤ v (.load l)) →
      ∀ q s, Calls (S.loader (M := M) lim q s) w (v q) := fun w v h1 q s => by
    rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [loader]
    · exact ((Calls.call _ _).bind fun _ => Calls.alone _ _).mono (h1 l)
    · exact (Calls.alone _ _).mono (Nat.zero_le _)
    · exact (Calls.alone _ _).mono (Nat.zero_le _)
  refine ⟨(Hashes.wrap (fun q s => ?_) h.hash
      (((h.load.smul cL).add (h.start.smul cB)).add (h.finish.smul cF)) s).mono (by omega),
    Calls.wrap (c _ _ fun _ => le_rfl) h.load s,
    Calls.wrap (c _ (fun _ => 0) fun _ => le_rfl) (Calls.zero A) s,
    Calls.wrap (c _ (fun _ => 0) fun _ => le_rfl) (Calls.zero A) s⟩
  have := S.qbound_clients hc lim q s
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [loader]
  · exact ((Hashes.call _).bind fun _ => Hashes.hon this).mono (by simp)
  · exact Hashes.hon this
  · exact Hashes.hon this

/-- Sessions leave the records of keys alone. -/
theorem leaves_keys (lim : ℕ∞) (q) (hq : Cli.wLoad q = 0) (s : S.Clients) :
    Leaves (fun o => o.2.keys = s.keys ∧ o.2.valid = s.valid ∧ o.2.short = s.short ∧
      o.2.pinned = s.pinned) (S.clients lim q s) := by
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩
  · cases hq
  · simp only [clients]; split
    · exact .bind_all _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [clients]; split
    · split_ifs
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact .bind_all _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) (hl : ∀ H, ok H → S.LoadLaws H) {St : Type}
  (bl : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St)))
  (fin : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St))

/-- `loader` in front of the clients. -/
def loaderRun (lim : ℕ∞) : ∀ q : Cli (List Bytes), (S.client bl fin).Clients × S.Clients →
    Comp Q R (q.Ans Leak × (S.client bl fin).Clients × S.Clients)
  | .load l, s => S.clients ⊤ (.load l) s.2 >>= fun o' =>
      (fun o => (o.1, o.2, o'.2)) <$> (S.client bl fin).clients lim (.load l) s.1
  | q, s => (fun o => (o.1, o.2, s.2)) <$> (S.client bl fin).clients lim q s.1

include hM hl in
theorem keyBad_le_loader (good lim) (A : Env M Leak α) : (S.client bl fin).keyBad good lim A ≤
    S.keyAdv good (wrap ((S.client bl fin).loader lim) A {}) := by
  have e : ∀ p : PMF Bool, p false = Pr p (· = false) := fun p => by
    rw [Privacy.Pr_eq_tsum, tsum_eq_single false] <;> simp
  rw [keyAdv_eq, keyBad, keyBad, e, e, serve_wrap_of _ _ (S.loaderRun bl fin lim) ?_, bind_map_left]
  · refine judge_le hM (fun _ s x => s = x.1 ∧ s.valid = x.2.valid ∧ s.short = x.2.short ∧
      s.pinned = x.2.pinned) ?_ A (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) ?_
    · rintro H o q s ⟨s1, s'⟩ ⟨h0, h1, h2, h3⟩
      obtain rfl : s = s1 := h0
      dsimp only at h1 h2 h3
      have other : ∀ q, Cli.wLoad q = 0 → Lift (fun o (o' : _ × _ × S.Clients) => o.1 = o'.1 ∧
          o.2 = o'.2.1 ∧ o.2.valid = o'.2.2.valid ∧ o.2.short = o'.2.2.short ∧
          o.2.pinned = o'.2.2.pinned) 0 (((S.client bl fin).clients lim q s).eval H)
          (((fun o => (o.1, o.2, s')) <$> (S.client bl fin).clients lim q s).eval H) := fun q hq => by
        rw [eval_map]
        refine Lift.map_right (Lift.refl _ fun a ha => ?_)
        obtain ⟨-, a1, a2, a3⟩ := ((S.client bl fin).leaves_keys lim q hq s).may ha
        exact ⟨rfl, rfl, a1.trans h1, a2.trans h2, a3.trans h3⟩
      rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩
      · obtain ⟨v, hv⟩ := (hl H o).validate pk r
        simp only [loaderRun, clients, eval_bind, eval_map, show (S.validate pk r).eval H = _ from hv,
          PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
        exact Lift.pure ⟨rfl, rfl, by simp [h1], h2, by simp [h3]⟩
      · obtain ⟨v, hv⟩ := (hl H o).stored sh r
        simp only [loaderRun, clients, ← h1]
        split_ifs
        · simp only [eval_bind, eval_map, show (S.stored sh r).eval H = _ from hv,
            PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
          exact Lift.pure ⟨rfl, rfl, rfl, by simp [h2], by simp [h3]⟩
        · simp only [eval_bind, eval_map, PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
          exact Lift.pure ⟨rfl, rfl, rfl, h2, h3⟩
      · exact other (.start k t x) rfl
      · exact other (.finish j r) rfl
    · rintro H o a s ⟨s1, s'⟩ ⟨-, h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [keyJudge, h1, h2, h3]
      exact le_rfl
  · intro q s
    rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp [loader, loaderRun]

include hM hl in
theorem keyBad_le {cL cB cF} (hc : (S.client bl fin).ClientCosts cL cB cF) {good εk}
    (core : S.KeyCore M good εk) (lim) {A : Env M Leak α} {qH qL qS qF} (h : EnvBound A qH qL qS qF) :
    (S.client bl fin).keyBad good lim A ≤ εk (qH + cL * qL + cB * qS + cF * qF) qL :=
  (S.keyBad_le_loader hM hl bl fin good lim A).trans (core _ _ _ (envBound_loader _ hc h lim _))

include hM hl in
/-- **Key soundness and binding** for every adversary against the clients. -/
theorem keyAdv_le {cL cB cF} (hc : S.ClientCosts cL cB cF) {good εk} (core : S.KeyCore M good εk)
    {A : Env M Leak α} {qH qL qS qF} (h : EnvBound A qH qL qS qF) :
    S.keyAdv good A ≤ εk (qH + cL * qL + cB * qS + cF * qF) qL :=
  S.keyBad_le hM hl S.blind S.finalize hc core ⊤ h

end Sylvanite.Final.Scheme
