import LargeFew.Proof.Wire.Ends.Sem

/-! # Code that reads the tables alone is the same beside any other calls -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
variable {p : Profile} {R : Rings p} {α β : Type} {X : Type} {Y : X → Type}

def lift (q : Bare R α) : With R X Y α := q.via fun | .inr z => look z
theorem lift_pure (a : α) : lift (pure a) = (pure a : With R X Y α) := rfl
theorem lift_bind (q : Bare R α) (f : α → Bare R β) : lift (q >>= f) = (lift q >>= fun a => lift (f a) : With R X Y β) := via_bind ..
theorem lift_map (f : α → β) (q : Bare R α) : lift (f <$> q) = (f <$> lift q : With R X Y β) := via_map ..
theorem lift_look (z : Table R) : lift (look z) = (look z : With R X Y _) := via_call ..
theorem lift_sample (l : PMF α) : lift (sample l) = (sample l : With R X Y α) := rfl
theorem lift_each {n} (f : Fin n → Bare R α) : lift (each n f) = (each n fun i => lift (f i) : With R X Y _) := via_each ..
theorem lift_ite (c : Prop) [Decidable c] (q q' : Bare R α) : lift (if c then q else q') = (if c then lift q else lift q' : With R X Y α) := via_ite ..
theorem lift_elim {γ : Type} (o : Option γ) (q : Bare R α) (f : γ → Bare R α) : lift (o.elim q f) = (o.elim (lift q) fun a => lift (f a) : With R X Y α) := by
  cases o <;> rfl
theorem lift_mapM {γ : Type} (f : γ → Bare R α) (l : List γ) : lift (l.mapM f) = (l.mapM fun a => lift (f a) : With R X Y _) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, lift_bind, ih, lift_pure]
theorem lift_foldlM {γ : Type} (f : α → γ → Bare R α) (l : List γ) (a : α) : lift (l.foldlM f a) = (l.foldlM (fun a c => lift (f a c)) a : With R X Y _) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.foldlM_cons, lift_bind, ih]

variable (C C' : Finset p.Helper) (Cs : Finset p.Signer)
theorem lift_macs (x a) : lift (macs Cs x a) = (macs Cs x a : With R X Y _) := by simp only [macs, lift_each, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_macsHold (j x m) : lift (macsHold C j x m) = (macsHold C j x m : With R X Y _) := by
  simp only [macsHold, lift_map, lift_each, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_hand (key V ν x a) : lift (hand C C' Cs key V ν x a) = (hand C C' Cs key V ν x a : With R X Y _) := by
  simp only [hand, eachAttempt, lift_bind, lift_map, lift_each, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_chain (v i j) : lift (chain v i j) = (chain v i j : With R X Y _) := by simp only [chain, lift_bind, lift_mapM, lift_look, lift_pure] <;> rfl
theorem lift_bodies (v j) : lift (bodies v j) = (bodies v j : With R X Y _) := by
  simp only [bodies, lift_bind, lift_map, lift_each, lift_ite, lift_look, lift_pure, lift_chain] <;> rfl
theorem lift_send (j v) : lift (send C Cs j v) = (send C Cs j v : With R X Y _) := by
  simp only [send, shares, keys, lift_bind, lift_map, lift_each, lift_ite, lift_look, lift_pure, lift_bodies] <;> rfl
theorem lift_respond (j v i) : lift (respond C j v i) = (respond C j v i : With R X Y _) := by
  simp only [respond, shares, lift_bind, lift_map, lift_look] <;> rfl
theorem lift_opening (ask : p.Signer → ℕ → ℕ → Word → Bare R Digest) (l e) :
    lift (opening ask l e) = (opening (fun a b c d => lift (ask a b c d)) l e : With R X Y _) := by simp only [opening, lift_each, lift_ite, lift_pure]
theorem lift_read (M : Coins p) (j n i e) : lift (M.read j n i e) = (M.read j n i e : With R X Y _) := by simp only [Coins.read, lift_elim, lift_look, lift_pure] <;> rfl
theorem lift_barred (M : Coins p) (l j) : lift (M.barred Cs l j) = (M.barred Cs l j : With R X Y _) := by
  simp only [Coins.barred, lift_bind, lift_each, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_tie (M : Coins p) (j n i e) : lift (M.tie j n i e) = (M.tie j n i e : With R X Y _) := by simp only [Coins.tie, lift_map, lift_look] <;> rfl
theorem lift_test (M : Coins p) (j l own e) : lift (M.test j l own e) = (M.test j l own e : With R X Y _) := by
  simp only [Coins.test, lift_map, lift_opening, lift_read]
theorem lift_lock (M : Sums R) (v i j k) : lift (M.read v i j k) = (M.read v i j k : With R X Y _) := by simp only [Sums.read, lift_elim, lift_look, lift_pure] <;> rfl
theorem lift_handing (M : Sums R) (done Ω a x) : lift (M.handing C done Ω a x) = (M.handing C done Ω a x : With R X Y _) := by
  simp only [Sums.handing, eachAttempt, lift_bind, lift_each, lift_ite, lift_look, lift_pure, lift_sample] <;> rfl
theorem lift_unlock (M : Sums R) (j v i Z) : lift (M.unlock Cs j v i Z) = (M.unlock Cs j v i Z : With R X Y _) := by
  simp only [Sums.unlock, lift_bind, lift_foldlM, lift_look, lift_pure, lift_sample] <;> rfl
theorem lift_fake (M : Sums R) (y j v d) : lift (M.fake C Cs y j v d) = (M.fake C Cs y j v d : With R X Y _) := by
  simp only [Sums.fake, Sums.closing, Sums.rest, lift_bind, lift_map, lift_each, lift_ite, lift_elim, lift_foldlM, lift_look, lift_pure, lift_sample, lift_bodies,
    lift_unlock] <;> rfl

variable (g : Bytes → Out) (Q : ℕ) (key : Key)
theorem hashed_lift (q : Bare R α) : hashed g (lift q) = onCells q := by
  rw [hashed, lift, via_via, onCells]; congr 1; funext x; rcases x with x | x; exacts [x.elim, via_call ..]
theorem relayed_lift (q : Bare R α) (u) : relayed g C Cs Q key (lift q) u = (·, u) <$> onCells q := by
  rw [relayed, lift, serve_via, onCells, ← serve_still]; congr 1; funext x u; rcases x with x | x; exacts [x.elim, serve_call ..]

end LargeFew.Wire.Ends
