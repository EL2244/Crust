import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.ByteCountWire
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β γ σ Q ι : Type} {R : Q → Type}

theorem path_bind {act : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {z b z'}
    (h : Path act (p.bind f) z b z') : ∃ a z₁, Path act p z a z₁ ∧ Path act (f a) z₁ b z' := by
  induction p generalizing z with
  | ret a => exact ⟨a, z, ⟨rfl, rfl⟩, h⟩
  | draw p g ih => obtain ⟨c, h⟩ := h; obtain ⟨a, z₁, u, v⟩ := ih c h; exact ⟨a, z₁, ⟨c, u⟩, v⟩
  | ask x g ih => obtain ⟨y, z₀, e, h⟩ := h; obtain ⟨a, z₁, u, v⟩ := ih y h; exact ⟨a, z₁, ⟨y, z₀, e, u⟩, v⟩
variable (o : Oracles) (h : Bytes → Dig)
def Wp (p : W G β) (s : Wires G) (z : GameState G) (P : Option β → Wires G → GameState G → Prop) : Prop :=
  ∀ r s' z', Path (Acts o h) (p s) z (r, s') z' → P r s' z'
variable {o h} {s : Wires G} {z : GameState G} {P : Option β → Wires G → GameState G → Prop}
theorem Wp.mono {p : W G β} {P'} (u : Wp o h p s z P) (v : ∀ r s' z', P r s' z' → P' r s' z') : Wp o h p s z P' :=
  fun r s' z' e => v _ _ _ (u r s' z' e)
theorem wp_bind {p : W G α} {f : α → W G β}
    (u : Wp o h p s z fun r s' z' => r.elim (P none s' z') fun a => Wp o h (f a) s' z' P) : Wp o h (p >>= f) s z P := by
  intro r s' z' e
  rw [Byte.wc_bind_eq] at e
  obtain ⟨⟨a, s₁⟩, z₁, e₁, e₂⟩ := path_bind e
  have := u _ _ _ e₁
  cases a with
  | none => obtain ⟨e, rfl⟩ := e₂; cases e; exact this
  | some a => exact this _ _ _ e₂
theorem wp_pure {b : β} (u : P (some b) s z) : Wp o h (pure b) s z P := by rintro r s' z' ⟨e, rfl⟩; cases e; exact u
theorem wp_fail (u : P none s z) : Wp o h (failure : W G β) s z P := by rintro r s' z' ⟨e, rfl⟩; cases e; exact u
theorem wp_get {f : Wires G → W G β} (u : Wp o h (f s) s z P) : Wp o h (get >>= f) s z P := u
theorem wp_set {s' : Wires G} {f : Unit → W G β} (u : Wp o h (f ()) s' z P) : Wp o h (set s' >>= f) s z P := u
theorem wp_modify {g : Wires G → Wires G} {f : Unit → W G β} (u : Wp o h (f ()) (g s) z P) : Wp o h (modify g >>= f) s z P := u
theorem wp_down {x : Vault G} {f : x.Reply → W G β} (u : ∀ y z', Acts o h x z y z' → Wp o h (f y) s z' P) :
    Wp o h (down x >>= f) s z P := by
  rintro r s' z' ⟨y, z₁, e, v⟩; exact u y z₁ e _ _ _ v
theorem wp_need {p : Prop} {f : Unit → W G β} (n : P none s z) (u : p → Wp o h (f ()) s z P) : Wp o h (need' p >>= f) s z P := by
  unfold need'; split_ifs with c
  exacts [u c, wp_fail n]

variable (o h)
def Still (sure : Prop) (p : W G β) (U : β → Prop) : Prop :=
  ∀ s z, Wp o h p s z fun r s' z' => s' = s ∧ z' = z ∧ (sure → r.isSome) ∧ ∀ a, r = some a → U a
variable {o h} {sure : Prop} {U : β → Prop}
theorem wp_then {p : W G α} {U : α → Prop} {f : α → W G β} (u : Still o h sure p U) (n : ¬ sure → P none s z)
    (go : ∀ a, U a → Wp o h (f a) s z P) : Wp o h (p >>= f) s z P := wp_bind <| (u s z).mono <| by
  rintro (_ | a) s' z' ⟨rfl, rfl, v, w⟩
  exacts [n fun c => by simpa using v c, go a (w a rfl)]
theorem wp_still {p : W G β} (u : Still o h sure p U) (n : ¬ sure → P none s z) (go : ∀ a, U a → P (some a) s z) :
    Wp o h p s z P := (u s z).mono <| by
  rintro (_ | a) s' z' ⟨rfl, rfl, v, w⟩
  exacts [n fun c => by simpa using v c, go a (w a rfl)]
theorem Still.mono {p : W G β} {U' : β → Prop} {sure' : Prop} (u : Still o h sure p U) (v : ∀ a, U a → U' a)
    (w : sure' → sure := by exact id) : Still o h sure' p U' :=
  fun s z => (u s z).mono fun _ _ _ e => ⟨e.1, e.2.1, fun c => e.2.2.1 (w c), fun a m => v a (e.2.2.2 a m)⟩
theorem still_pure {b : β} (u : U b) : Still o h sure (pure b : W G β) U :=
  fun _ _ => wp_pure ⟨rfl, rfl, fun _ => rfl, fun _ e => by cases e; exact u⟩
theorem still_fail : Still o h False (failure : W G β) U := fun _ _ => wp_fail ⟨rfl, rfl, False.elim, fun _ e => by cases e⟩
theorem still_bind {p : W G α} {V : α → Prop} {f : α → W G β} (u : Still o h sure p V) (v : ∀ a, V a → Still o h sure (f a) U) :
    Still o h sure (p >>= f) U := fun s z =>
  wp_then u (fun c => ⟨rfl, rfl, fun c' => (c c').elim, fun _ e => by cases e⟩) fun a w => v a w s z
theorem still_map {p : W G α} {f : α → β} (u : Still o h sure p fun a => U (f a)) : Still o h sure (f <$> p) U :=
  still_bind (f := fun a => pure (f a)) u fun _ w => still_pure w
theorem still_down {x : Vault G} {U : x.Reply → Prop} (u : ∀ z y z', Acts o h x z y z' → z' = z ∧ U y) :
    Still o h sure (down x) U := by
  rintro s z r s' z' ⟨y, z₁, e, v, rfl⟩; cases v
  exact ⟨rfl, (u _ _ _ e).1, fun _ => rfl, fun _ v => by cases v; exact (u _ _ _ e).2⟩
theorem still_sec {x : SecretCall G} {free} : Still o h sure (down (.sec x free)) (Answers h x) := still_down fun _ _ _ e => ⟨e.2, e.1⟩
theorem still_sec' {x : SecretCall G} {free} : Still o h sure (down (.sec x free)) fun _ => True := still_sec.mono fun _ _ => trivial
theorem still_hash (w : String) (l : List Bytes) : Still o h sure (Hash (G := G) w l) (· = hashOf h w l) := still_sec
theorem still_need (p : Prop) : Still o h False (need' p : W G Unit) fun _ => p := by
  unfold need'; split_ifs with c
  exacts [still_pure c, still_fail]
theorem still_mapM {f : ι → W G α} {V : ι → α → Prop} (u : ∀ i, Still o h sure (f i) (V i)) :
    ∀ l : List ι, Still o h sure (l.mapM f) (List.Forall₂ V l)
  | [] => still_pure .nil
  | i :: l => by
    rw [List.mapM_cons]
    exact still_bind (u i) fun a w => still_bind (still_mapM u l) fun b w' => still_pure (.cons w w')
theorem still_mapM' {f : ι → W G α} (u : ∀ i, Still o h sure (f i) fun _ => True) (l : List ι) :
    Still o h sure (l.mapM f) fun _ => True := (still_mapM u l).mono fun _ _ => trivial
theorem still_filterM {f : ι → W G Bool} (u : ∀ i, Still o h sure (f i) fun _ => True) (l : List ι) :
    Still o h sure (l.filterM f) fun _ => True := by
  unfold List.filterM
  refine still_bind (V := fun _ => True) ?_ fun _ _ => still_pure trivial
  suffices e : ∀ (l acc : List ι), Still o h sure (List.filterAuxM f l acc) fun _ => True from e l []
  intro l
  induction l with
  | nil => intro acc; exact still_pure trivial
  | cons x l ih => intro acc; exact still_bind (u x) fun b _ => ih _
theorem still_keyHash (key : KeyInfo) : Still o h sure (keyHash (G := G) key) (· = keyOf o h key.rho key.t) := by
  unfold keyHash
  refine still_bind (V := (· = o (.a key.rho))) (still_down fun _ _ _ e => ⟨e.2, e.1⟩) ?_
  rintro _ rfl
  refine still_bind (still_hash _ _) ?_
  rintro _ rfl
  exact still_hash _ _
theorem still_entry (l : Link G) (b : Message G) (f : Field G) : Still o h sure (l.entry b f) fun _ => True := by
  unfold Link.entry
  split
  all_goals repeat' (first
    | exact still_pure trivial | exact still_sec' | exact still_down fun _ _ _ e => ⟨e, trivial⟩
    | refine still_map ?_ | refine still_mapM' (fun _ => ?_) _ | split)
theorem still_message (l : Link G) (b : Message G) : Still o h sure (l.message b) fun _ => True := by
  unfold Link.message
  refine still_map (still_mapM' (fun f => ?_) _)
  refine still_bind (still_entry l b f) fun x _ => ?_
  split
  all_goals repeat' (first | exact still_pure trivial | exact still_sec' | refine still_map ?_ | refine still_mapM' (fun _ => ?_) _)
theorem still_echo (l : Link G) (b : Message G) {name S} (F : l.fields = [.echo name S S]) (m : l.party ∈ S) (n : S.erase l.party ≠ []) :
    Still o h sure (l.message b) (1 < ·.length) := by
  unfold Link.message
  have E : l.fields.filter (l.party ∈ ·.senders l.task) = [.echo name S S] := by
    rw [F]; exact List.filter_eq_self.2 fun a u => by rw [List.mem_singleton.1 u]; exact decide_eq_true m
  rw [E]
  refine still_map ((still_mapM (V := fun f y => f = .echo name S S → 1 < y.length) (fun f => ?_) _).mono ?_)
  · by_cases e : f = .echo name S S
    · subst e
      refine still_bind (still_entry l b _) fun x _ => ?_
      refine still_map ((still_mapM (V := fun _ y => y.length = 32) (fun j => still_sec) _).mono fun y w _ => ?_)
      change List.Forall₂ _ (S.erase l.party) y at w
      generalize S.erase l.party = L at n w
      cases w with
      | nil => exact (n rfl).elim
      | cons w _ => simp only [List.length_append, List.flatten_cons, w]; omega
    · refine Still.mono ?_ (U := fun _ => True) fun _ _ c => (e c).elim
      refine still_bind (still_entry l b f) fun x _ => ?_
      split
      all_goals repeat' (first | exact still_pure trivial | exact still_sec' | refine still_map ?_ | refine still_mapM' (fun _ => ?_) _)
  · rintro _ (_ | ⟨w, ⟨⟩⟩); simpa using w rfl
theorem still_spoiled (l : Link G) (x : Cut G) : Still o h sure (l.spoiled x) fun _ => True := by
  unfold Link.spoiled
  refine still_map (still_filterM (fun y => ?_) _)
  dsimp only
  split
  all_goals first | exact still_pure trivial | exact still_map still_sec'
theorem still_keyed (k : Kit G) (l : Link G) (x : Cut G) (s : Wires G) : Still o h False (l.keyed k x s)
    fun l' => ∃ keys runs apart, l' = { l with keys := keys, runs := runs, apart := apart } := by
  unfold Link.keyed
  have tail (y : Bytes) : Still o h False (do
      let got ← x.ps.mapM fun ((_, j), ct) => do
        need' (k.K.ct ct)
        let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
        (j, ·) <$> down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c) ([l.task.part j, l.task.part l.party, y] ++ c)))
      let keys (j : Party G) := (got.lookup j).getD (l.keys j)
      let runs ← (l.task.partners l.party).mapM fun j => (j, ·) <$> down (.sec (.run (keys j) (l.sid :: (l.ends j).map l.task.part)))
      let apart := x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent l.party).1 = ct
      pure { l with keys := keys, runs := fun j => (runs.lookup j).getD 0, apart := apart.map (·.1.2) } : W G (Link G))
      fun l' => ∃ keys runs apart, l' = { l with keys := keys, runs := runs, apart := apart } :=
    still_bind (still_mapM' (fun _ => still_bind (still_need _) fun _ _ => still_map still_sec') _) fun _ _ =>
      still_bind (still_mapM' (fun _ => still_map still_sec') _) fun _ _ => still_pure ⟨_, _, _, rfl⟩
  dsimp only
  split_ifs
  exacts [still_bind (still_pure (U := fun _ => True) trivial) fun _ _ => tail _, still_bind (still_hash _ _) fun _ _ => tail _]
theorem wp_put {P : Option Bytes → Wires G → GameState G → Prop} (l : Link G) (c : ℕ) (x : Response G) {U : Bytes → Prop} (u : ∀ b, x = .sent b → Still o h True (l.message b) U)
    (go : ∀ y b op, (op = true → Flew x) → (Flew x → U y) → (¬ Flew x → l.task.attempts = 0 → y.length ≤ 1) →
      P (some y) { s with links := s.links.set c { l with last := b, isOpen := op } } z) : Wp o h (l.put c x) s z P := by
  cases x with
  | sent b => exact wp_modify (wp_still (u b rfl) (fun c => (c trivial).elim) fun y w =>
      go y b _ (fun _ => ⟨b, rfl⟩) (fun _ => w) fun n => (n ⟨b, rfl⟩).elim)
  | complaint j => exact wp_modify (wp_pure (go _ l.last false (by simp) (by rintro ⟨_, ⟨⟩⟩) fun _ _ => by simp [le]))
  | _ => exact wp_modify (wp_pure (go _ l.last false (by simp) (by rintro ⟨_, ⟨⟩⟩) fun _ _ => by simp))
end MoulinMajority.WithoutKeyFile.Approvals.Wire
