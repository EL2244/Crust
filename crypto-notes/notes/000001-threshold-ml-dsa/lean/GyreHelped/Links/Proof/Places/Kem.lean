import GyreHelped.Links.Proof.Places.Served
import GyreHelped.Links.Proof.Lazy.Rule
import GyreHelped.Links.Proof.Keeps
/-! # The client of the KEM service on the fine table -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Function Common Common.Channels GyreHelped.Engine
open Common.Channels.Fixed (pinH)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- The calls of the play with peeks, as calls of the links. -/
def expandAsk : (x : (net p L).Ask κ ⊕ Peek p L κ) → Prog ((net p L).Ask κ) Net.Ask.Reply (Two Net.Ask.Reply (fun _ => Fq) x)
  | .inl a => cutAsk a <$> call (R := Net.Ask.Reply) a
  | .inr x => (fun v => (ofRaw x.1.1).get x.1.2 v x.2) <$> call (R := Net.Ask.Reply) (.raw x.1.1)
theorem wired_signal (x : Call p L κ) : (cutSignal x).via Links.wired = Links.wired x := by
  rcases x with x | x | x
  · exact via_call _ _
  · exact via_call _ _
  · cases x <;> exact via_call _ _
theorem wired_expand (x : Call p L κ ⊕ Peek p L κ) : (expand x).via Links.wired = (wired x).via (beside expandAsk) := by
  rcases x with (x | x | x) | x <;>
    simp only [expand, cutUse, wired, links, via_map, via_call, via_pure, Links.wired, beside, expandAsk]

variable (cap : Cap p) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem ends_cut (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124) (hC : PartiesCut) (hN : PartiesNeat) {φ : Run p × Bytes × Sig → State p L → Prop}
    (hφ : ∀ y s, φ y (cutParties s) = φ y s) (𝒜 : Adversary p L κ) (keys) :
    Links.ends H E sl cap.n φ (lift 𝒜) keys = (ends cap H E sl φ 𝒜 keys).via expandAsk := by
  unfold Links.ends ends Links.served
  rw [via_map, aside_via, via_via]
  simp only [← wired_expand]
  rw [← via_via, ← served_cut cap H E sl hp hs _ 𝒜 keys hC hN, via_map, via_via]
  simp only [wired_signal, aside, serve_map, Functor.map_map, hφ]

/-- A whole table with its streams cut. -/
def cutRaw (g : (x : (net p L).Raw κ) → x.Out) : (x : (net p L).Raw κ) → x.Out := fun x => cutOut ofRaw x (g x)
theorem cutValue_default (y : Value p) : cutOut ofValue y (default : y.Out L) = default := by
  cases y <;> first | rfl | (funext i; exact ite_self _)
section Generic
variable {N : Net} {S : ℕ} (pub : N.Pair S → κ.EK) (own : N.R → N.P → Key × Key)
theorem oracle_pin (x : N.Raw κ) (g : (x : N.Raw κ) → x.Out) : (Net.oracle (S := S) x).via (pinH g) = pure (g x) := via_call _ _
theorem real_use (g : (x : N.Raw κ) → x.Out) (r me q out y u) : (Net.real pub own (.use r me q out y) u).via (pinH g) =
    pure ((u.1.key r me q (.inl y)).elim default fun k => if out then g (.use k me q y) else g (.use k q me y), u) := by
  simp only [Net.real, via_map]
  cases u.1.key r me q (.inl y) with
  | none => rfl
  | some w => cases out <;> rfl
theorem real_raw (g : (x : N.Raw κ) → x.Out) (x u) : (Net.real pub own (.raw x) u).via (pinH g) = pure (g x, u) := rfl
theorem lazy_pin (g : (x : N.Raw κ) → x.Out) (a u) : (Lazy.real pub a u).via (beside (pinH g)) =
    (Lazy.seedsOf a).elim (pure 0) (fun c => call (R := Two Kem.Ask.Reply fun _ => Key × Key) (.inr c)) >>= fun own =>
      ((Net.real pub (fun _ _ => own) a u).via (pinH g)).via fun y => call (R := Two Kem.Ask.Reply fun _ => Key × Key) (.inl y) := by
  unfold Lazy.real
  rw [via_bind]
  refine congrArg₂ (· >>= ·) (by cases Lazy.seedsOf a; exacts [rfl, via_call _ _]) (funext fun own => ?_)
  rw [via_via, via_via]
  exact congrArg (Prog.via · _) (funext fun y => via_call _ _)
theorem lazy_map {g g' : (x : N.Raw κ) → x.Out} {a u} {f : a.Reply → a.Reply} (h : ∀ own, (Net.real pub own a u).via (pinH g') =
    (fun r => (f r.1, r.2)) <$> (Net.real pub own a u).via (pinH g)) : (Lazy.real pub a u).via (beside (pinH g')) =
      (fun r => (f r.1, r.2)) <$> (Lazy.real pub a u).via (beside (pinH g)) := by
  rw [lazy_pin, lazy_pin, _root_.map_bind]
  exact bind_congr fun own => by rw [h, via_map]
theorem lazy_raw (g : (x : N.Raw κ) → x.Out) (x u) : (Lazy.real pub (.raw x) u).via (beside (pinH g)) = pure (g x, u) := rfl
/-- A call of the oracle at a value under a key. -/
def atValue {G : Type} : G ⊕ N.Raw κ → Bool | .inr (.use ..) => true | _ => false
theorem real_quiet (a : N.Ask κ) (ha : (a matches .use .. | .raw _) = false) (u) : (Net.real pub own a u).Calls atValue 0 := by
  obtain ⟨b, l⟩ := u
  have e (y) (k : κ.EK) : (Net.encapsulate (N := N) (S := S) y k).Calls atValue 0 := by
    cases y; exacts [.sample _ _, .call_zero rfl 0]
  have pe {β : Type} (a : N.P) {f : N.P → Net.Code N κ S β} (h : ∀ b, (f b).Calls atValue 0) : (Net.peers a f).Calls atValue 0 :=
    calls_eachOf fun _ => .ite (h _).map trivial
  cases a with
  | raw | use => cases ha
  | tag r me q z =>
    refine .map ?_
    cases b.key r me q (.inr z)
    exacts [trivial, .call_zero rfl 0]
  | test r me T z τ =>
    refine .ite (calls_before (calls_eachOf fun q => .ite ?_ trivial) fun _ => trivial) trivial
    cases b.key r me q (.inr (z q))
    exacts [trivial, .call_zero rfl 0]
  | _ =>
    simp only [Net.real]
    split
    all_goals
      repeat' first
        | exact trivial | exact e _ _ | exact Prog.Calls.call_zero rfl 0 | exact Prog.Calls.sample _ _ | refine .ite ?_ ?_
        | refine pe _ fun _ => ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_
end Generic
theorem real_cut {S : ℕ} (g : (x : (net p L).Raw κ) → x.Out) (pub : (net p L).Pair S → κ.EK) (own) (a : (net p L).Ask κ) (u) :
    (Net.real pub own a u).via (pinH (cutRaw g)) = (fun r => (cutAsk a r.1, r.2)) <$> (Net.real pub own a u).via (pinH g) := by
  have other (ha) := via_congr_calls (real_quiet pub own a ha u) (h := pinH (cutRaw g)) (h' := pinH g) fun x hx => by
    rcases x with x | x
    · rfl
    · cases x <;> first | rfl | cases hx
  cases a with
  | raw x => rw [real_raw, real_raw]; rfl
  | use r me q out y =>
    rw [real_use, real_use, map_pure]
    refine congrArg (fun v => pure (v, u)) ?_
    cases u.1.key r me q (.inl y) with
    | none => exact (cutValue_default y).symm
    | some w => cases out <;> rfl
  | _ => exact (other rfl).trans (id_map _).symm

theorem raw_streams (x : (net p L).Raw κ) (e) (h : ofRaw x = some e) : (unif (Fin p.len → Fq)).map e.symm = x.law := by
  cases x with
  | use k a b y => cases y <;> first | (cases h; exact PMF.map_id _) | cases h
  | _ => cases h
instance (x : (net p L).Raw κ) : Countable x.Out := by cases x <;> infer_instance

theorem sameKem_of (hC : PartiesCut) (hN : PartiesNeat) (hR : RuleCut) : SameKem := by
  intro p L sl κ cap H E 𝒜 count n hp hs pub
  refine same_fine ofRaw Net.Raw.law raw_streams fun g => ?_
  rw [aside_via, aside_via, Lazy.wins_eq]
  unfold seeded Lazy.seeded
  rw [ends_cut cap H E sl hp hs hC hN fun y s => propext (hR p L sl H E count n y s hp hs), via_map, via_map, via_serve, via_serve, serve_via]
  congr 3
  funext x u
  have t (y) : (thinned (p := p) (L := L) (κ := κ) (S := cap.runs) y).via (beside (pinH (parts ofRaw g))) = beside (pinH (cutRaw g)) y := by
    rcases y with y | c
    · simp only [thinned, unseeded, via_via, via_call, beside]
      rw [← via_via, thin_pin]
      rfl
    · exact via_call _ _
  rcases x with a | x
  · refine (via_via _ _ _).trans ((congrArg (Prog.via · _) (funext t)).trans ((lazy_map pub fun own => real_cut g pub own a u).trans ?_))
    exact (serve_map_call (fun x s => (Lazy.real pub x s).via (beside (pinH g))) a _ u).symm
  · exact .trans rfl (serve_map_call (fun x s => (Lazy.real pub x s).via (beside (pinH g))) (.raw x.1.1) _ u).symm
end GyreHelped.Links.Places
