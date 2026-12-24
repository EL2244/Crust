-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCountZero`.
import MoulinHelped.Adaptive.OnBytes.Proof.ByteCount
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Count
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Adaptive MoulinHelped.Adaptive.OnBytes MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte
open Common (Layer Gains Sends onBelow)
open Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem mine_zero {I Q α' I' Q' α'' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α' I' R' α''} {o : Q → Bool}
    {c : Q' ⊕ L.Z → Bool} {Inv : L.σ → Prop} (u : L.Steps o c Inv 0) : ∀ (p : Prog Q R α') (s : L.σ), Inv s → L.Mine o c p s 0 := by
  intro p
  induction p with
  | ret a => intro s i; exact u.last a s i
  | draw q k ih => intro s i; exact fun b _ => ih b s i
  | ask x k ih =>
    intro s i
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => ih r s i
    · exact (u.host x s hx i).imp fun r m e => Pass.mine_mono (ih r.1 r.2 e) (Nat.zero_le _)

theorem own_zero {I Q α' I' Q' α'' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α' I' R' α''} {o : Q → Bool}
    {c : Q' ⊕ L.Z → Bool} {Inv : L.σ → Prop} (u : L.Steps o c Inv 0) (A : I → Prog Q R α') : L.Own o c A 0 :=
  fun i => (u.first i).imp fun y _ e => Pass.mine_mono (mine_zero u (A y.1) y.2 e) (Nat.zero_le _)

section Zero
variable {Q : Type} {R : Q → Type} {β γ : Type} {c : Q → Bool}
theorem calls0_bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Law.Calls c p 0) (g : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 :=
  Law.calls_bind.2 (Law.spends_of_calls h le_rfl fun a _ _ => Law.calls_mono (g a) (Nat.zero_le _))
theorem calls0_map {p : Prog Q R β} (f : β → γ) (h : Law.Calls c p 0) : Law.Calls c (f <$> p) 0 :=
  Law.calls_map.2 h
theorem calls0_seq {p : Prog Q R (β → γ)} {q : Prog Q R β} (h : Law.Calls c p 0) (h' : Law.Calls c q 0) :
    Law.Calls c (p <*> q) 0 := by
  show Law.Calls c (p >>= fun f => f <$> q) 0
  exact calls0_bind h fun f => calls0_map f h'
theorem calls0_mapM {δ : Type} (f : δ → Prog Q R β) (g : ∀ a, Law.Calls c (f a) 0) :
    ∀ l : List δ, Law.Calls c (l.mapM f) 0
  | [] => trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact calls0_bind (g a) fun b => calls0_bind (calls0_mapM f g l) fun _ => trivial
theorem calls0_ask {x : Q} (hx : c x = false) : Law.Calls c (.ask x .ret : Prog Q R (R x)) 0 :=
  ⟨by simp [hx], fun _ => trivial⟩
end Zero

theorem calls_via_inl {Q Z : Type} {R : Q → Type} {V : Z → Type} {β : Type} (c : Q → Bool)
    (p : Prog Q R β) (n : ℕ) (h : Law.Calls c p n) :
    Law.Calls (onBelow c) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b n (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩

theorem calls0_safely (x : SecretCall G) (hx : Low.isOra (.inr x) = false) : Law.Calls Low.isOra (safely x) 0 := calls0_ask hx
theorem calls0_bare (x : StepCall G) (hx : Low.isOra (.inl x) = false) : Law.Calls Low.isOra (bare x) 0 := calls0_ask hx

theorem arc_calls0 (l : Link G) (o i j : Party G) : Law.Calls Low.isOra (l.streamsFor o i j) 0 := by
  unfold Link.streamsFor
  refine calls0_bind (calls0_mapM _ (fun u => calls0_seq (calls0_map _ ?_) ?_) _) fun _ => trivial
  all_goals
    dsimp only
    split_ifs
    · exact calls0_ask rfl
    · exact calls0_ask rfl
    · trivial

theorem pads_calls0 (ideal : Bool) (l : Link G) : Law.Calls Low.isOra (l.pads ideal) 0 :=
  calls0_map _ (calls0_mapM _ (fun _ => calls0_seq (calls0_map _ (calls0_ask rfl)) (calls0_ask rfl)) _)

theorem round_calls0 (ideal : Bool) (l : Link G) (c y) : Law.Calls Low.isOra (l.round ideal c y) 0 := by
  unfold Link.round
  split_ifs
  · exact pads_calls0 ..
  · refine calls0_bind (calls0_bare _ rfl) fun b => ?_
    split_ifs; exacts [pads_calls0 .., trivial]
theorem repad_calls0 (ideal : Bool) (l : Link G) : Law.Calls Low.isOra (l.repad ideal) 0 := by
  have two (y j) : Law.Calls Low.isOra (l.signed y j) 0 := calls0_seq (calls0_map _ (calls0_ask rfl)) (calls0_ask rfl)
  refine calls0_map _ (calls0_mapM _ (fun j => calls0_bind (two _ j) fun _ => calls0_map _ ?_) _)
  split_ifs; exacts [two _ j, trivial]

theorem showSeeds_calls0 (ideal : Bool) (l : Link G) (c : List ℕ) (d : ℕ → Pair) : Law.Calls Low.isOra (l.discloseSeeds ideal c d) 0 :=
  calls0_map _ (calls0_mapM _ (fun _ => by exact calls0_safely _ rfl) _)

theorem wide_calls0 (ideal : Bool) (x e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) :
    Law.Calls Low.isOra (wideStep ideal x e r p d) 0 := by
  unfold wideStep
  split_ifs
  · refine calls0_bind (calls0_bare _ rfl) fun _ => calls0_bind (calls0_bare _ rfl) fun _ => calls0_bind (calls0_bare _ rfl) fun _ => ?_
    split_ifs
    exacts [trivial, calls0_map _ (calls0_safely _ rfl)]
  · exact calls0_bind (calls0_safely _ rfl) fun _ => calls0_bare _ rfl

theorem vault_answer0 (ideal : Bool) (x : Vault G) (hx : ¬ Vault.isOra x) : Law.Calls Low.isOra (x.answer ideal) 0 := by
  cases x with
  | ora z => exact absurd rfl hx
  | count => exact calls0_map _ (calls0_ask rfl)
  | look => exact calls0_map _ (calls0_ask rfl)
  | start j t => exact calls0_ask rfl
  | sign c ts msg => exact calls0_ask rfl
  | peek c r => exact calls0_ask rfl
  | owed l => exact repad_calls0 ..
  | fastSign l c ts msg => exact calls0_bind (round_calls0 ..) fun _ => calls0_bare _ rfl
  | sec y free =>
    cases y with
    | ask f => exact absurd rfl hx
    | _ => exact calls0_ask rfl
  | step l r p =>
    show Law.Calls _ (l.runBelow.elim _ _) 0
    rcases l.runBelow with e | e
    · refine calls0_bind (calls0_mapM _ (fun j => calls0_seq (calls0_map _ (arc_calls0 l _ _ _)) (arc_calls0 l _ _ _)) _) fun _ => ?_
      have fin (d : List Pair) (q : Private G) : Law.Calls Low.isOra (match l.wide with
          | none => bare (.reply e r q (d.getD · 0) 0) | some x => wideStep ideal x e r q (d.getD · 0)) 0 := by
        cases l.wide
        exacts [calls0_bare _ rfl, wide_calls0 ..]
      dsimp only
      split_ifs
      · exact calls0_bind (calls0_mapM _ (fun _ => by exact calls0_safely _ rfl) _) fun _ => fin ..
      · exact fin [] _
    · dsimp only [Sum.elim_inr]; split_ifs
      exacts [calls0_bind (round_calls0 ..) fun _ => calls0_bare _ rfl, calls0_bare _ rfl]
  | abort l =>
    show Law.Calls _ (match l.runBelow with | .inl e => _ | _ => _) 0
    rcases l.runBelow with e | e
    · refine calls0_bind (calls0_bare _ rfl) fun y => ?_
      rcases y with _ | _ | _ | ⟨keys, d⟩
      all_goals first
        | trivial
        | exact calls0_seq (calls0_map _ (showSeeds_calls0 _ _ _ _)) (calls0_map _ (calls0_mapM _ (fun _ => by exact calls0_safely _ rfl) _))
    · trivial
  | audit l b => exact showSeeds_calls0 _ _ _ _
  | fall h P F L =>
    exact calls0_bind (calls0_mapM _ (fun _ => calls0_map _ (calls0_bare _ rfl)) _) fun _ => calls0_map _ (calls0_safely _ rfl)

theorem vault_steps (ideal : Bool) (I α' : Type) :
    (vault (G := G) ideal I α').Steps Vault.isOra (onBelow Low.isOra) (fun _ => True) 0 := by
  refine ⟨fun _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩
  show Law.Spends _ ((fun a => (a, s)) <$> (x.answer ideal).via _) 0 _
  exact Law.spends_map.2 (Law.calls_iff.1 (calls_via_inl _ _ _ (vault_answer0 ideal x (by simpa using hx))))
theorem calls_side {Z Q' : Type} {V : Z → Type} {R' : Q' → Type} {β : Type} (c : Q' → Bool) (p : Prog Z V β) :
    Law.Calls (onBelow c) (p.via fun y => (.ask (.inr y) .ret : Prog (Q' ⊕ Z) (Two R' V) (V y))) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => exact ⟨le_rfl, fun r => ih r⟩

theorem core_steps_of (last : α → Stand G → X Bool) (c : SecretCall G → Bool) (w : ℕ) (hc : ∀ y, ¬ Low.isOra (.inr y) → (c y).toNat ≤ w) :
    (core last).Steps Low.isOra (onBelow c) (fun _ => True) w := by
  refine ⟨fun _ => trivial, fun x s hx _ => ?_, fun a s _ => Law.calls_mono (calls_side c _) (Nat.zero_le _)⟩
  rcases x with b | y
  · exact Law.calls_iff.1 (Law.calls_mono (calls_side c _) (Nat.zero_le _))
  · exact ⟨hc y hx, fun _ => trivial⟩

theorem core_steps (last : α → Stand G → X Bool) :
    (core last).Steps Low.isOra (onBelow Sec.isOra) (fun _ => True) 0 :=
  core_steps_of last _ 0 fun y hy => by cases y <;> simp_all [Low.isOra, Sec.isOra]
theorem core_steps_msgs (last : α → Stand G → X Bool) :
    (core last).Steps Low.isOra (onBelow (!Sec.isOra ·)) (fun _ => True) 1 :=
  core_steps_of last _ 1 fun _ _ => Bool.toNat_le _
end MoulinHelped.Adaptive.OnBytes.Linking.Count
