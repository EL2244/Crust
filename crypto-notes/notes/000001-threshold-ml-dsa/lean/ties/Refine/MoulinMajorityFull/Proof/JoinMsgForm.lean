import Refine.MoulinMajorityFull.Proof.JoinMsgRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Msg
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

theorem call_g (X : Tables) {s : Bytes} (y : Bytes) (hs : s ≠ label "tie") : X.call (.g s y) = X.fn (.g s y) := by
  unfold Tables.call; exact dif_neg (fun h => hs h.1)
set_option maxRecDepth 100000 in
theorem label_ne (key : Bool) : label (if key then "key" else "seed") ≠ label "tie" := by cases key <;> decide

theorem runC_mapM_still (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) {γ : Type} (xs : List γ)
    (g : γ → Prog Q R α) (v : γ → α) (s : σ) (f : Feed) (hg : ∀ x ∈ xs, runC ch ans (g x) s f = (v x, s, f)) :
    runC ch ans (xs.mapM g) s f = (xs.map v, s, f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, runC_bind, hg x (by simp)]
    simp only
    rw [runC_bind, ih (fun y hy => hg y (by simp [hy]))]
    rfl

variable (k : Kit G) (X : Tables) (ch : Pick)
theorem safeAt_brief (n : ℕ) (key : Bool) (y : List Bytes) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.commitHash n key y) s f =
      ((X.fn (.g (label (if key then "key" else "seed")) (encode (s.1.names.getD n [] :: y)))).read 0 192, s, f) := by
  cases key <;> rfl
theorem safeAt_tag (n : ℕ) (y : List Bytes) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.tag n y) s f = ((X.fn (.prf (s.1.pairs.getD n []) (label "echo") (encode y))).read 0 32, s, f) := rfl
theorem runW_sec (x : SecretCall G) (hx : x.kept = false) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (MoulinMajority.down (.sec x hx)) w b f =
      ((some (safeAt k X ch x b.2 f).1, w), (b.1, (safeAt k X ch x b.2 f).2.1), (safeAt k X ch x b.2 f).2.2) := rfl
theorem runW_audit (l : Link G) (B : Message G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (MoulinMajority.down (.audit l B)) w b f =
      ((some ((l.audited.sort (· ≤ ·)).flatMap fun c => b.2.1.names.getD (l.seeds.getD c 0) []), w), b, f) := by
  show (let r := vaultAt k X ch (.audit l B) b f; ((some r.1, w), r.2.1, r.2.2)) = _
  unfold vaultAt
  simp only [Vault.answer, Link.discloseSeeds]
  rw [map_eq_pure_bind, runC_bind, runC_mapM_still ch _ _ _ (fun c => b.2.1.names.getD (l.seeds.getD c 0) []) b f
    (fun c _ => rfl)]
  simp only [List.flatMap]
  rfl

variable {k X ch} {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed} {L : Line}
theorem alike_brief (n : ℕ) (key : Bool) (y : List Bytes) (x : Bytes) (hx : b.2.1.names.getD n [] = x) :
    Alike k X ch w b f L (MoulinMajority.down (.sec (.commitHash n key y))) ((·.read 0 192) <$> gAt (if key then "key" else "seed") (x :: y)) := by
  refine ⟨(X.fn (.g (label (if key then "key" else "seed")) (encode (x :: y)))).read 0 192, ?_, ?_⟩
  · refine (runW_sec k X ch (.commitHash n key y) rfl w b f).trans ?_
    rw [safeAt_brief, hx]
  · show (Exit.ok (Except.ok ((X.call (.g (label (if key then "key" else "seed")) (encode (x :: y)))).read 0 192)), L) = _
    rw [call_g X _ (label_ne key)]
theorem alike_tag (n : ℕ) (y : List Bytes) (key : Bytes) (hk : b.2.1.pairs.getD n [] = key) :
    Alike k X ch w b f L (MoulinMajority.down (.sec (.tag n y))) ((·.read 0 32) <$> prfAt key "echo" y) := by
  refine ⟨(X.fn (.prf key (label "echo") (encode y))).read 0 32, ?_, rfl⟩
  refine (runW_sec k X ch (.tag n y) rfl w b f).trans ?_
  rw [safeAt_tag, hk]
theorem alike_audit (l : Link G) (B : Message G) (S : List Bytes) (hS : l.seeds.map (b.2.1.names.getD · []) = S)
    (hc : ∀ c ∈ l.audited, c < l.seeds.length) :
    Alike k X ch w b f L (MoulinMajority.down (.audit l B)) (pure ((l.audited.sort (· ≤ ·)).flatMap fun c => S.getD c [])) := by
  refine ⟨_, runW_audit k X ch l B w b f, ?_⟩
  show (Exit.ok (Except.ok ((l.audited.sort (· ≤ ·)).flatMap fun c => S.getD c [])), L) = _
  congr 3
  apply List.flatMap_congr
  intro c hc'
  have h := hc c ((Finset.mem_sort _).1 hc')
  subst hS
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
end Msg
end Refine.MoulinMajorityFull
