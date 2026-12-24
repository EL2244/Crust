import Sylvanite.Proof.Math.Final.ClientDefs
/-! Query bounds of the wrappers of the client games. -/
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α β : Type} (S : Scheme Q R Leak)

theorem EnvBound.map {A : Env M Leak α} {qH qL qS qF} (h : EnvBound A qH qL qS qF) (f : α → β) :
    EnvBound (f <$> A) qH qL qS qF :=
  ⟨h.hash.map f, h.load.map f, h.start.map f, h.finish.map f⟩

theorem calls_unshort (w : Cli (List Bytes) → ℕ) (hs : ∀ k k' t x, w (.start k t x) = w (.start k' t x))
    (q s) : Calls (S.unshort (M := M) q s) w (w q) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [unshort]
  · exact (Calls.call w _).map _
  · split_ifs
    · exact ((Calls.alone _ w).map _).mono (Nat.zero_le _)
    · exact Calls.pure ..
  · exact ((Calls.call w _).map _).mono (hs ..).le
  · exact (Calls.call w _).map _

theorem envBound_unshort {A : Env M Leak α} {qH qL qS qF cL} (h : EnvBound A qH qL qS qF)
    (hc : ∀ sh r, (S.stored sh r).QBound cL) (s) :
    EnvBound (wrap S.unshort A s) (qH + cL * qL) qL qS qF where
  hash := Hashes.wrap (w := fun q => cL * Cli.wLoad q) (fun q s => by
    rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [unshort]
    · exact ((Hashes.call _).map _).mono (Nat.zero_le _)
    · split_ifs
      · exact ((Hashes.hon (hc sh r)).map _).mono (by simp [Cli.wLoad])
      · exact Hashes.pure ..
    · exact ((Hashes.call _).map _).mono (Nat.zero_le _)
    · exact ((Hashes.call _).map _).mono (Nat.zero_le _)) h.hash (h.load.smul cL) s
  load := Calls.wrap (S.calls_unshort _ fun _ _ _ _ => rfl) h.load s
  start := Calls.wrap (S.calls_unshort _ fun _ _ _ _ => rfl) h.start s
  finish := Calls.wrap (S.calls_unshort _ fun _ _ _ _ => rfl) h.finish s

theorem short_unshort (A : Env M Leak α) (s) : Calls (wrap S.unshort A s) Cli.wShort 0 :=
  Calls.wrap (w := fun _ => 0) (fun q s => by
    rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [unshort]
    · exact (Calls.call _ _).map _
    · split_ifs
      · exact (Calls.alone _ _).map _
      · exact Calls.pure ..
    · exact (Calls.call _ _).map _
    · exact (Calls.call _ _).map _) (Calls.zero A) s

theorem calls_limit (lim) (w : Cli (List Bytes) → ℕ) (q n) :
    Calls (limit (M := M) (Leak := Leak) lim q n) w (w q) := by
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [limit]
  · exact (Calls.call w _).map _
  · exact (Calls.call w _).map _
  · split_ifs
    · exact Calls.pure ..
    · exact (Calls.call w _).map _

theorem envBound_limit {A : Env M Leak α} {qH qL qS qF} (h : EnvBound A qH qL qS qF) (lim n) :
    EnvBound (wrap (limit lim) A n) qH qL qS qF where
  hash := Hashes.wrap (w := fun _ => 0) (m := 0) (fun q s => by
    rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [limit]
    · exact (Hashes.call _).map _
    · exact (Hashes.call _).map _
    · split_ifs
      · exact Hashes.pure ..
      · exact (Hashes.call _).map _) h.hash (Calls.zero A) n
  load := Calls.wrap (calls_limit _ _) h.load n
  start := Calls.wrap (calls_limit _ _) h.start n
  finish := Calls.wrap (calls_limit _ _) h.finish n

theorem short_limit {A : Env M Leak α} {m} (h : Calls A Cli.wShort m) (lim n) :
    Calls (wrap (limit lim) A n) Cli.wShort m := Calls.wrap (calls_limit _ _) h n

theorem envBound_leftRight {A : M.Adv (Cli Sides) (Cli.Ans Leak) α} {qH qL qS qF} (hH : Hashes A qH)
    (hL : Calls A Cli.wLoad qL) (hS : Calls A Cli.wStart qS) (hF : Calls A Cli.wFinish qF) (b s) :
    EnvBound (wrap (leftRight b) A s) qH qL qS qF := by
  have c : ∀ (w : ∀ {I}, Cli I → ℕ), (∀ l, w (I := List Bytes) (.load l) ≤ w (I := Sides) (.load l)) →
      (∀ k k' t x x', w (I := List Bytes) (.start k t x) ≤ w (I := Sides) (.start k' t x')) →
      (∀ j r, w (I := List Bytes) (.finish j r) ≤ w (I := Sides) (.finish j r)) →
      ∀ q s, Calls (leftRight (M := M) (Leak := Leak) b q s) w (w q) := fun w h1 h2 h3 q s => by
    rcases q with l | ⟨k, t, x, k', x'⟩ | ⟨j, r⟩ <;> simp only [leftRight, loadRef]
    · exact ((Calls.call _ _).map _).mono (h1 _)
    · split_ifs
      all_goals first | exact Calls.pure .. | exact ((Calls.call _ _).map _).mono (h2 ..)
    · exact ((Calls.call _ _).map _).mono (h3 ..)
  refine ⟨Hashes.wrap (w := fun _ => 0) (m := 0) (fun q s => ?_) hH (Calls.zero A) s,
    Calls.wrap (c @Cli.wLoad (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) fun _ _ => le_rfl) hL s,
    Calls.wrap (c @Cli.wStart (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) fun _ _ => le_rfl) hS s,
    Calls.wrap (c @Cli.wFinish (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) fun _ _ => le_rfl) hF s⟩
  rcases q with l | ⟨k, t, x, k', x'⟩ | ⟨j, r⟩ <;> simp only [leftRight, loadRef]
  · exact (Hashes.call _).map _
  · split_ifs
    all_goals first | exact Hashes.pure .. | exact (Hashes.call _).map _
  · exact (Hashes.call _).map _

theorem calls_pairs (b) {w : Cli (List Bytes) → ℕ} {v : Pop2 → ℕ} (h1 : ∀ l, w (.load l) ≤ v (.load l))
    (h2 : ∀ k k' t x x' k₀ k₁ x₀ x₁, w (.start k t x) + w (.start k' t x') ≤ v (.req k₀ k₁ t x₀ x₁))
    (h3 : ∀ j j' c r, w (.finish j r) ≤ v (.fin j' c r)) (q s) :
    Calls (pairs (M := M) (Leak := Leak) b q s) w (v q) := by
  rcases q with l | ⟨k, k', t, x, x'⟩ | ⟨j, c, r⟩ <;> simp only [pairs, loadRef]
  · exact (((Calls.call _ _).map _).map _).mono (h1 _)
  · by_cases f : Fair s.1 k k' x x'
    · rw [if_neg (not_not.2 f)]
      exact ((Calls.call _ _).bind fun _ => (Calls.call _ _).bind fun _ => Calls.pure _ _ 0).mono
        (h2 ..)
    · rw [if_pos f]; exact Calls.pure ..
  · exact ((Calls.call _ _).bind fun _ => Calls.pure _ _ 0).mono (h3 ..)

theorem envBound_pairs {A : M.Adv Pop2 (Pop2.Ans Leak) α} {qH qL qR qF} (hH : Hashes A qH)
    (hL : Calls A Pop2.wLoad qL) (hR : Calls A Pop2.wReq qR) (hF : Calls A Pop2.wFin qF) (b s) :
    EnvBound (wrap (pairs b) A s) qH qL (2 * qR) qF := by
  refine ⟨Hashes.wrap (w := fun _ => 0) (m := 0) (fun q s => ?_) hH (Calls.zero A) s,
    Calls.wrap (calls_pairs b (fun _ => le_rfl) (fun _ _ _ _ _ _ _ _ _ => le_rfl)
      fun _ _ _ _ => le_rfl) hL s,
    Calls.wrap (calls_pairs b (fun _ => le_rfl) (fun _ _ _ _ _ _ _ _ _ => le_rfl)
      fun _ _ _ _ => le_rfl) (hR.smul 2) s,
    Calls.wrap (calls_pairs b (fun _ => le_rfl) (fun _ _ _ _ _ _ _ _ _ => le_rfl)
      fun _ _ _ _ => le_rfl) hF s⟩
  rcases q with l | ⟨k, k', t, x, x'⟩ | ⟨j, c, r⟩ <;> simp only [pairs, loadRef]
  · exact ((Hashes.call _).map _).map _
  · by_cases f : Fair s.1 k k' x x'
    · rw [if_neg (not_not.2 f)]
      exact (Hashes.call _).bind fun _ => (Hashes.call _).bind fun _ => Hashes.pure _ 0
    · rw [if_pos f]; exact Hashes.pure ..
  · exact (Hashes.call _).bind fun _ => Hashes.pure _ 0

end Sylvanite.Final.Scheme
