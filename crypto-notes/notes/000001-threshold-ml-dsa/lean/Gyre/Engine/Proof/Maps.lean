import Gyre.Engine.Proof.Run
import Gyre.Circuit.Main
/-! # Key generation and signing commute with maps of algebras -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S S' α β : Type} [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S']

/-- The gates of the next round of a circuit. -/
def nextGates : Circ S α → List (S × S × S) | .ret _ => [] | .ask r _ => gatesOf r
/-- Each circuit reads its piece of the opened vector. -/
def feed (cs : List (Circ S α)) (o : List Fq) : List (Circ S α) := cs.mapIdx fun i c => match c with
  | .ret a => .ret a
  | .ask r k => k ((o.drop ((cs.take i).flatMap nextGates).length).take (gatesOf r).length)
/-- The circuit has ended. -/
def Ended (c : Circ S α) : Prop := ∃ a, c = .ret a
/-- The joint round. -/
def jointRound (gates : Bool) (cs : List (Circ S α)) : Round S :=
  if gates then ⟨cs.flatMap nextGates, []⟩ else ⟨[], (cs.flatMap nextGates).map fun g => -g.2.2⟩
omit [Algebra Fq S] in
theorem together_zero (gates : Bool) (cs : List (Circ S α)) : together gates 0 cs = .ret cs := rfl
omit [Algebra Fq S] in
theorem together_ended (gates : Bool) (n : ℕ) {cs : List (Circ S α)} (h : ∀ c ∈ cs, Ended c) : together gates n cs = .ret cs := by
  cases n with
  | zero => rfl
  | succ n => rw [together, if_pos]; intro c hc; obtain ⟨a, rfl⟩ := h c hc; rfl
omit [Algebra Fq S] in
theorem together_succ (gates : Bool) (n : ℕ) {cs : List (Circ S α)} (h : ¬ ∀ c ∈ cs, Ended c) :
    together gates (n + 1) cs = .ask (jointRound gates cs) fun o => together gates n (feed cs o) := by
  rw [together, if_neg]
  · rfl
  · intro h'; apply h; intro c hc; have := h' c hc; cases c with
    | ret a => exact ⟨a, rfl⟩
    | ask => simp at this

variable (φ : S →ₐ[Fq] S')
/-- A round under a map. -/
def roundMap (ψ : S → S') (r : Round S) : Round S' := ⟨r.gates.map fun g => (ψ g.1, ψ g.2.1, ψ g.2.2), r.plain.map ψ⟩
theorem gatesOf_map (r : Round S) : gatesOf (roundMap φ r) = (gatesOf r).map (Claim.map φ) := by
  simp [gatesOf, roundMap, Claim.map, Function.comp_def]
theorem nextGates_image (ψ : α → β) (c : Circ S α) : nextGates (c.image φ ψ) = (nextGates c).map (Claim.map φ) := by
  cases c with
  | ret => rfl
  | ask r k => exact gatesOf_map φ r
theorem flat_image (ψ : α → β) (cs : List (Circ S α)) :
    (cs.map (Circ.image φ ψ)).flatMap nextGates = (cs.flatMap nextGates).map (Claim.map φ) := by
  simp [List.flatMap_map, List.map_flatMap, nextGates_image]
theorem feed_image (ψ : α → β) (cs : List (Circ S α)) (o : List Fq) :
    feed (cs.map (Circ.image φ ψ)) o = (feed cs o).map (Circ.image φ ψ) := by
  apply List.ext_getElem (by simp [feed])
  intro i h1 h2
  simp only [feed, List.getElem_mapIdx, List.getElem_map, ← List.map_take, flat_image, List.length_map]
  generalize cs[i]'(by simpa [feed] using h1) = c
  cases c with
  | ret => rfl
  | ask r k =>
    have := gatesOf_map φ r
    simp only [roundMap] at this
    simp only [Circ.image, this, List.length_map]
omit [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] in
theorem ended_image (χ : S → S') (ψ : α → β) (c : Circ S α) : Ended (c.image χ ψ) ↔ Ended c := by
  cases c <;> simp [Ended, Circ.image]
theorem together_image (ψ : α → β) (gates : Bool) (n : ℕ) (cs : List (Circ S α)) :
    together gates n (cs.map (Circ.image φ ψ)) = (together gates n cs).image φ (List.map (Circ.image φ ψ)) := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
    by_cases h : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ h, together_ended]; · rfl
      simpa [ended_image] using h
    · rw [together_succ _ _ h, together_succ _ _ (by simpa [ended_image] using h), Circ.image]
      congr 1
      · cases gates <;> simp [jointRound, flat_image, Claim.map, Function.comp_def]
      · funext o; rw [feed_image, ih]
theorem bySums_image (ψ : α → β) (k : α → List (Claim S) → Plan S) (k' : β → List (Claim S') → Plan S')
    (hk : ∀ a cs, k' (ψ a) (cs.map (Claim.map φ)) = (k a cs).map φ) (c : Circ S α) (cs : List (Claim S)) :
    bySums k' (c.image φ ψ) (cs.map (Claim.map φ)) = (bySums k c cs).map φ := by
  induction c generalizing cs with
  | ret a => exact hk a cs
  | ask r c ih =>
    have := gatesOf_map φ r
    simp only [roundMap] at this
    simp only [Circ.image, bySums, Plan.map, this]
    congr 1
    · simp [Claim.map, Function.comp_def]
    · funext o; rw [← ih, List.map_append]; congr 2
      apply List.ext_getElem (by simp); intro i _ _; simp [Claim.map, map_held]
omit [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] in
theorem byShows_image (χ : S → S') (ψ : α → β) (k : α → Plan S) (k' : β → Plan S') (hk : ∀ a, k' (ψ a) = (k a).map χ)
    (c : Circ S α) (note : Note) : byShows k' (c.image χ ψ) note = (byShows k c note).map χ := by
  induction c generalizing note with
  | ret a => exact hk a
  | ask r c ih => simp only [Circ.image, byShows, Plan.map, ih]
theorem batch_image (ψ : α → β) (τ : ℕ → S) (c : Circ S α) (k : α → Plan S) (k' : β → Plan S')
    (hk : ∀ a, k' (ψ a) = (k a).map φ) : batch (φ ∘ τ) (c.image φ ψ) k' = (batch τ c k).map φ :=
  bySums_image φ ψ _ _ (fun a cs => by rw [hk, check_map]) c []

/-! ## The tasks are batches -/
/-- What follows the lock in key generation. -/
def keyRest (E : Rho → Mat) (k : Option (Material S)) : Plan S :=
  k.elim .stop fun k => .echo <| byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)
/-- The prepared attempts among what is left of the preparations. -/
def readyIn {ρ : Type} (left : List (Circ S (Option ρ))) : List ρ := left.filterMap fun | .ret r => r | _ => none
/-- The preparations of a signing batch, side by side. -/
def prepareAll (Γ : Suite) (A : Mat) (B : ℕ) (τ : ℕ → S) : Circ S (List (Circ S (Option (Γ.Ready S)))) :=
  together true Γ.rounds ((List.range B).map fun b => Γ.prepare A fun i => τ (2944 + Γ.len * b + i))
theorem keygen_eq (E : Rho → Mat) (τ : ℕ → S) : keygen E τ = batch τ (keyPrepare fun i => τ (2944 + i)) (keyRest E) := rfl
theorem sign_eq (Γ : Suite) (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (w B : ℕ) (τ : ℕ → S) :
    sign Γ H a t s1 w B τ = batch τ (prepareAll Γ a.2 B τ) fun left => spend Γ H (.of a t) t s1 w (2 * B) none (readyIn left) := by
  unfold sign batch prepareAll readyIn
  congr 1; funext left cs; congr 3; funext c; cases c <;> rfl
/-- The circuit still runs. -/
def running : Circ S α → Bool | .ask .. => true | _ => false
/-- After the joint openings of a set: the last vector of the first attempt that still runs, if there is one. -/
def afterSet (yes no : Plan S) (left : List (Circ S α)) : Plan S :=
  match left.find? running with
  | some (.ask last _) => .tell last.plain yes
  | _ => no
/-- The digest of a message. -/
def muOf (H : Bytes → Out) (pk : PK) (m : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ m))
section Spend
variable (Γ : Suite) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 S) (w : ℕ)
theorem spend_zero (m : Option Bytes) (rs : List (Γ.Ready S)) : spend Γ H pk t s1 w 0 m rs = .stop := by
  cases m <;> cases rs <;> rfl
theorem spend_nil (n : ℕ) (m : Option Bytes) : spend Γ H pk t s1 w n m [] = .stop := by cases m <;> cases n <;> rfl
theorem spend_none (n : ℕ) {rs : List (Γ.Ready S)} (h : rs ≠ []) :
    spend Γ H pk t s1 w (n + 1) none rs = .ask fun m => .echo <| spend Γ H pk t s1 w n (some m) rs := by
  cases rs with | nil => exact absurd rfl h | cons => rfl
theorem spend_some (n : ℕ) (m : Bytes) {rs : List (Γ.Ready S)} (h : rs ≠ []) :
    spend Γ H pk t s1 w (n + 1) (some m) rs =
      byShows (afterSet (spend Γ H pk t s1 w n none (rs.drop (w + 1))) (spend Γ H pk t s1 w n (some m) (rs.drop (w + 1))))
        (together false Γ.joint ((rs.take (w + 1)).map (Γ.finish H pk.A t s1 · (muOf H pk m))))
        ((rs.take (w + 1)).map fun r => (Γ.pub r, m)) := by
  cases rs with
  | nil => exact absurd rfl h
  | cons =>
    rw [spend]; congr 1; funext left; unfold afterSet
    have e : ∀ f g : Circ S (Option Sig) → Bool, (∀ c, f c = g c) → left.find? f = left.find? g := fun f g h => by rw [funext h]
    rw [e _ running fun c => by cases c <;> rfl]
    generalize left.find? running = y
    rcases y with _ | _ | _ <;> rfl
end Spend
omit [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] in
theorem afterSet_image (χ : S → S') (ψ : α → β) (yes no : Plan S) (left : List (Circ S α)) :
    afterSet (yes.map χ) (no.map χ) (left.map (Circ.image χ ψ)) = (afterSet yes no left).map χ := by
  induction left with
  | nil => rfl
  | cons c left ih => cases c with
    | ret a => simpa [afterSet, Circ.image, running] using ih
    | ask r k => rfl
omit [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] in
theorem readyIn_image {ρ ρ' : Type} (χ : S → S') (ψ : ρ → ρ') (left : List (Circ S (Option ρ))) :
    readyIn (left.map (Circ.image χ (Option.map ψ))) = (readyIn left).map ψ := by
  simp only [readyIn, List.filterMap_map, List.map_filterMap]
  congr 1; funext c; cases c <;> rfl
theorem spend_map {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 S) (w n : ℕ) (m : Option Bytes)
    (rs : List (Γ.Ready S)) : spend Γ H pk t (φ ∘ s1) w n m (rs.map (G.map φ)) = (spend Γ H pk t s1 w n m rs).map φ := by
  induction n generalizing m rs with
  | zero => rw [spend_zero, spend_zero]; rfl
  | succ n ih =>
    by_cases h : rs = []
    · subst h; rw [List.map_nil, spend_nil, spend_nil]; rfl
    · cases m with
      | none => rw [spend_none _ _ _ _ _ _ _ h, spend_none _ _ _ _ _ _ _ (by simpa using h)]; simp only [Plan.map, ih]
      | some m =>
        rw [spend_some _ _ _ _ _ _ _ _ h, spend_some _ _ _ _ _ _ _ _ (by simpa using h), ← List.map_drop, ← List.map_take, ih, ih,
          ← byShows_image φ (List.map (Circ.image φ id)) _ _ (afterSet_image φ id _ _), ← together_image]
        congr 1
        · congr 1; simp only [List.map_map]; apply List.map_congr_left; intro r _
          exact G.finish_map S S' φ.toLinearMap (map_one φ) H pk.A t s1 r _
        · simp [G.pub_map, Function.comp_def]
theorem prepareAll_map {Γ : Suite} (G : Γ.Good) (A : Mat) (B : ℕ) (τ : ℕ → S) :
    prepareAll Γ A B (φ ∘ τ) = (prepareAll Γ A B τ).image φ (List.map (Circ.image φ (Option.map (G.map φ)))) := by
  unfold prepareAll
  rw [← together_image, List.map_map]; congr 1; apply List.map_congr_left; intro b _
  exact G.prepare_map S S' φ.toLinearMap (map_one φ) A fun i => τ (2944 + Γ.len * b + i)
theorem keyRest_map (E : Rho → Mat) (k : Option (Material S)) : keyRest E (k.map (Material.map φ)) = (keyRest E k).map φ := by
  cases k with
  | none => rfl
  | some k =>
    have := (Main.natural S S' φ.toLinearMap (map_one φ)).2.1 E k
    have h2 : keyFinish E (Material.map φ k) = (keyFinish E k).image φ id := this
    simp only [keyRest, Option.map, Option.elim, Plan.map]
    rw [h2]
    exact congrArg _ (byShows_image φ id (fun x : Rho × Vec 6 Fq => Plan.store x.1 x.2 k.s1)
      (fun x => Plan.store x.1 x.2 (Material.map φ k).s1) (fun _ => rfl) _ _)
theorem keyPrepare_map (κ : KeyTape S) : keyPrepare (φ ∘ κ) = (keyPrepare κ).image φ (Option.map (Material.map φ)) :=
  (Main.natural S S' φ.toLinearMap (map_one φ)).1 κ
theorem programIn_map {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (task : Task p) :
    programIn Γ H E n (φ ∘ s1) (φ ∘ τ) task = (programIn Γ H E n s1 τ task).map φ := by
  cases task with
  | keygen =>
    simp only [programIn]; split_ifs
    · rw [keygen_eq, keygen_eq, ← batch_image φ _ _ _ _ _ (keyRest_map φ E), ← keyPrepare_map]; rfl
    · rfl
  | sign name w B =>
    simp only [programIn]; split_ifs
    · rw [sign_eq, sign_eq, prepareAll_map φ G]
      exact batch_image φ _ _ _ _ _ fun left => by rw [readyIn_image, spend_map]
    · rfl
end Gyre.Engine
