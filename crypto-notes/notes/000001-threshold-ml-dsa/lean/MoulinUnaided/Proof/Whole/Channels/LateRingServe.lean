import MoulinUnaided.Proof.Whole.Channels.KeyBridge
import MoulinUnaided.Proof.Whole.Channels.LateNetLawful
import MoulinUnaided.Proof.Whole.Channels.LateRingBook
open _root_.Common Common.Coin Common.Hop Moulin.Engine MoulinUnaided.Whole.DigestLayer
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.Ring
open Classical Finset
open _root_.Common (ofCoins Leaves)
open _root_.Common (Game Nothing)
open MoulinUnaided.Whole.BaseView (Can)
variable {G : Setup} {T : Kinds} {N : Hosts G} {Q Z Z' β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

theorem Ends.leaves {p : Coin.Prog Q R β} {P} (h : Ends (fun _ _ _ _ => True) p () P) (e : (x : Q) → Common.Prog Z V (R x)) :
    Leaves (P · ()) ((ofCoins p).via e) := by
  induction p with
  | ret a => exact h
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => exact leaves_bind (leaves_true (e x)) fun r _ => ih r (h r () trivial)
theorem leaves_via {p : Common.Prog Z V β} {P} (h : Leaves P p) (e : (x : Z) → Common.Prog Z' V' (V x)) : Leaves P (p.via e) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun i => ih i (h i)
  | ask x k ih => exact leaves_bind (leaves_true (e x)) fun r _ => ih r (h r)
theorem vault_did (f : Prf G T) (level tab) (y : Svc N T) (v : Vault G T) :
    Ends (fun _ _ _ _ => True) (vault f level tab y v) () fun r _ => Grew v r.2 ∧ Did y r.1 v r.2 := by
  have any {γ : Type} (p : Asking N T γ) (s : Unit) : Ends (fun _ _ _ _ => True) p s fun _ _ => True :=
    Ends.keeps (I := fun _ => True) (fun _ _ _ _ _ => id) p trivial
  have same : Grew v v := ⟨List.prefix_rfl, id⟩
  have add (b k) : Grew v (v.add b k).2 := ⟨List.prefix_append _ _, id⟩
  have clean (k) : Clean (v.add false k).2 (v.add false k).1 := ⟨k, by simp [Vault.add]⟩
  cases y with
  | pair s label ct =>
    exact .ite (fun _ => ⟨add _ _, clean _⟩) fun _ => .bind (any _ _) fun _ _ _ => .bind (any _ _) fun _ _ _ => ⟨add _ _, clean _⟩
  | pairC => exact .bind (any _ _) fun _ _ _ => ⟨add _ _, trivial⟩
  | outside => exact .map ((any _ _).mono fun _ _ _ => ⟨same, trivial⟩)
  | eval => exact .map ((any _ _).mono fun _ _ _ => ⟨by dsimp only; split <;> exact same, trivial⟩)
  | test => exact .ite (fun _ => ⟨same, trivial⟩) fun _ => .map ((any _ _).mono fun _ _ _ => ⟨same, trivial⟩)
  | agree h h' => exact ⟨⟨List.prefix_rfl, fun e => by simp [Vault.flag, e]⟩, by
      by_cases e : v.key h = v.key h' <;> simp [Did, Vault.flag, e]⟩
  | lose => exact ⟨⟨List.prefix_rfl, fun e => by simp [Vault.flag]⟩, by simp [Did, Vault.flag]⟩
  | read => exact ⟨same, trivial⟩
theorem raise_left (p : Common.Prog Z V β) : raise (V := Two V V') (p.via fun z => Common.call (Sum.inr (Sum.inl z))) = BaseView.left p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => exact congrArg (Common.Prog.ask _) (funext ih)
variable {I α : Type} {Λ : Game I R α}
theorem can_inside {p : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {a}
    (h : Can (sides (N := N) (T := T) Λ) (raise (inside Λ p)) a) : Can Λ.ν (raise p) a := Can.left (raise_left (raise p) ▸ h)
theorem can_run {p : Coin.Prog Q R β} {z a} (h : Can Λ.ν (raise ((ofCoins p).serve Λ.host z)) a) :
    ∃ T T', (a.1, a.2, T') ∈ (run Λ p (z, T)).support :=
  let ⟨T, T', h⟩ := h; ⟨T, T', run_eq p (z, T) ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩⟩
theorem can_law {x z a} (h : Can Λ.ν (raise (Λ.host x z)) a) : ∃ T T', (a.1, a.2, T') ∈ (Λ.law x (z, T)).support :=
  let ⟨T, T', h⟩ := h; ⟨T, T', (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩⟩
end MoulinUnaided.Whole.Pairwise.Ring

namespace MoulinUnaided.Whole.DigestLayer.Ring
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.Ring
open _root_.Common (Game Nothing)
open MoulinUnaided.Whole.BaseView (Can)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {view : Λ.σ → View G It} {Tie : List (Moulin.Engine.Task G) → Λ.σ → Prop}
  {Good Has} {N : Hosts G} {f : Prf G (chained G It Pad Share Long)} {level : ℕ}
  {ora : Pairwise.Drawn N → (y : Ora N _) → Above (game A nb Λ B) N (chained G It Pad Share Long) Nothing y.Reply}
  (hG : G.Ok) (hB : B.Lawful Λ Good view Has) (hT : Ties B view Tie)
include hG hB hT
theorem inner_step (k : Pairwise.Drawn N) (y : Pairwise.Low (net (I := I) A B) N) (t r)
    (h : Can (sides (game A nb Λ B)) (raise (Pairwise.inner f (game A nb Λ B) (sight A B) level ora k y t)) r) :
    (eye I A nb B view Tie).step y t.2 r.1 r.2.2 := by
  obtain ⟨m, ⟨b, s⟩, v⟩ := t
  have same : Grew v v := ⟨List.prefix_rfl, id⟩
  cases y with
  | aim x =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_run (can_inside ho)
    rw [show (net (I := I) A B).aim x m = (fun y : Book G It × View G It => y.1.aim A B y.2 x) <$> Coin.call Call.book from rfl,
      run_map, run_call, law_book hB, PMF.pure_map] at ho
    obtain ⟨a, z⟩ := o
    cases (PMF.mem_support_pure_iff _ _).1 ho
    exact ⟨id, same, rfl, rfl, fun hg a ha => aimed_at (I := I) hG hg.2.1 hg.1 ha⟩
  | go x off =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_run (can_inside ho)
    rw [show (net (I := I) A B).go x off m = (·, ()) <$> Coin.call (Call.pass x off) from rfl, run_map, run_call] at ho
    obtain ⟨⟨r, z, _⟩, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain ⟨rfl, rfl⟩ : o = ((r, ()), z) ∧ _ = T' :=
      ⟨Prod.ext (congrArg (·.1) e).symm (congrArg (·.2.1) e).symm, congrArg (·.2.2) e⟩
    have le := lost_stays hB _ _ _ _ hr
    rw [law_pass hB] at hr
    exact ⟨le.lost, same, fun hg => pass_step hG hT hr hg⟩
  | ora x =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_law (can_inside ho)
    refine ⟨(lost_stays hB _ _ _ _ ho).lost, same, fun hx => ?_⟩
    cases x <;> try cases hx
    exact law_free hB _ _ _ _ ho
  | logged i n d x =>
    cases h.pure
    refine ⟨id, same, rfl, fun hb hg hn c j t hc => ?_⟩
    obtain ⟨y, hy, rfl, rfl, rfl, -⟩ := of_decide_eq_true hb
    exact heard hG hg.2.1 hg.1 hg.2.2.1 hy hn hc
  | sealed => cases h.pure; exact ⟨id, same, rfl⟩
  | refit x t n π r' =>
    cases h.pure
    simp only [sight]
    split
    exacts [⟨id, same, fun hg => ⟨hg.1, hg.2.1, hg.2.2.1, hT.regate _ _ _ _ hg.2.2.2⟩, rfl⟩,
      ⟨id, same, fun hg => ⟨hg.1, hg.2.1, hg.2.2.1, hT.repad _ _ _ _ _ _ hg.2.2.2⟩, rfl⟩, ⟨id, same, id, rfl⟩]
  | svc y =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    have := ho.leaves (leaves_via ((vault_did f level _ y v).leaves _) _)
    exact ⟨id, this.1, rfl, this.2⟩
theorem host_safe {K nb'} (x s r) (hs : (eye I A nb B view Tie).Safe s.2.1 s.2.2.2)
    (h : Can (sides (game A nb Λ B)) (raise (atopHost K nb' f (game A nb Λ B) (sight A B) level ora x s)) r) :
    (eye I A nb B view Tie).Safe r.2.2.1 r.2.2.2.2 := by
  obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
  rw [raise_serve] at ho
  exact Ends.can (·.2) (inner_step hG hB hT s.1) (layer_keeps nb' x hs) ho
end MoulinUnaided.Whole.DigestLayer.Ring
