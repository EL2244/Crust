import Refine.Glaze.Proof.Untailed.Top
import Refine.Glaze.Statement.Pairs
import Refine.Glaze.Proof.Reasons.Top
import Common.Tools.Same
/-! # The reductions at two lengths -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (via_bind via_map via_each via_pure via_via via_call via_sample serve_seq serve_map serve_call serve_sample)
section
variable {Q Q' Z Z' σ σ' α : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
/-- A layer commutes with a change of the calls above and below it. -/
theorem serve_sim (up : (x : Q) → Prog Q' A' (A x)) (down : (z : Z) → Prog Z' V' (V z)) (H : (x : Q) → σ → Prog Z V (A x × σ))
    (H' : (x : Q') → σ' → Prog Z' V' (A' x × σ')) (π : σ' → σ)
    (h : ∀ x s, ((fun r => (r.1, π r.2)) <$> (up x).serve H' s).Same ((H x (π s)).via down)) (p : Prog Q A α) :
    ∀ s, (Prod.fst <$> (p.via up).serve H' s).Same ((Prod.fst <$> p.serve H (π s)).via down) := by
  induction p with
  | ret a => exact fun _ => .refl _
  | draw l k ih => exact fun s => .right (sample l) fun b => ih b s
  | ask x k ih =>
    intro s
    have e1 : Prod.fst <$> ((Prog.ask x k).via up).serve H' s = (up x).serve H' s >>= fun r => Prod.fst <$> ((k r.1).via up).serve H' r.2 := by
      rw [← map_bind]; exact congrArg _ (serve_seq H' (up x) (fun r => (k r).via up) s)
    have e2 : (Prod.fst <$> (Prog.ask x k).serve H (π s)).via down = (H x (π s)).via down >>= fun r => (Prod.fst <$> (k r.1).serve H r.2).via down := by
      rw [← via_bind, ← map_bind]; rfl
    rw [e1, e2]
    refine (Prog.Same.right ((up x).serve H' s) fun r => ih r.1 r.2).trans (.trans (.of_eq ?_) ((h x s).left _))
    rw [bind_map_left]
end

variable {Y : Setup} (n : ℕ) {α β : Type}
def upPlayer : (y : Y.Point ⊕ Move Y) → Above₅ (Y.longer n) (Replies Y y)
  | .inl z => cutTo n z <$> call (R := Replies (Y.longer n)) (.inl z)
  | .inr (.send i S x) => call (R := Replies (Y.longer n)) (.inr (.send i S x))
  | .inr (.coins c x) => call (R := Replies (Y.longer n)) (.inr (.coins c x))
def upListener : (y : Y.Point ⊕ Move Y) → Prog ((Y.longer n).Point ⊕ Move (Y.longer n)) (Tells (Y.longer n)) (Tells Y y)
  | .inl z => cutTo n z <$> call (R := Tells (Y.longer n)) (.inl z)
  | .inr (.send i S x) => call (R := Tells (Y.longer n)) (.inr (.send i S x))
  | .inr (.coins c x) => call (R := Tells (Y.longer n)) (.inr (.coins c x))
def upModel : (y : Common.Threshold.Move Y.S) → Below (Y.longer n) y.Reply
  | .oracle z => cutTo n z <$> call (R := Common.Threshold.Move.Reply (S := (Y.longer n).S)) (.oracle z)
  | .step i run x => call (R := Common.Threshold.Move.Reply (S := (Y.longer n).S)) (.step i run x)
  | .ideal c x => call (R := Common.Threshold.Move.Reply (S := (Y.longer n).S)) (.ideal c x)
  | .corrupt i => call (R := Common.Threshold.Move.Reply (S := (Y.longer n).S)) (.corrupt i)

theorem up_look (z) : (look (Y := Y) (.inl z)).via (upPlayer n) = look (Y := Y.longer n) (.inl z) := rfl
theorem up_hashed (x) : (hashed (Y := Y) x).via (upPlayer n) = hashed (Y := Y.longer n) x := rfl
theorem up_look₁ (z) : (look₁ (Y := Y) z).via (upPlayer n) = look₁ (Y := Y.longer n) z := rfl
theorem up_look₂ (z) : (look₂ (Y := Y) z).via (upPlayer n) = look₂ (Y := Y.longer n) z := rfl
theorem up_members {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q) → Prog Q' A' (A x)) {Γ : Glaze.Game.Setting} (S : Finset (Party Γ.ρ)) (d : α)
    (f : Party Γ.ρ → Prog Q A α) : (forMembers (Γ := Γ) S d f).via h = forMembers (Γ := Γ) S d fun j => (f j).via h := by
  unfold forMembers; rw [via_each]; congr 1; funext j; split <;> rfl
variable (φ : Form) (k : Public) (S : Finset (Party Y.ρ)) (p : Pool)
theorem up_missed (made c) : (missed (Y := Y) S p made c).via (upPlayer n) = missed (Y := Y.longer n) S p (fun j => (made j).via (upPlayer n)) c := by
  unfold missed; rw [via_map, up_members]
theorem up_spoilt (t b a ct c sent raw j) :
    (spoilt (Y := Y) φ p t b a ct c sent raw j).via (upPlayer n) = spoilt (Y := Y.longer n) φ p t b a ct c sent raw j := by
  unfold spoilt
  split
  · rfl
  rw [show heard (Y := Y.longer n) φ p.blocks raw = heard (Y := Y) φ p.blocks raw from rfl]
  cases heard (Y := Y) φ p.blocks raw
  · rfl
  simp only [Option.elim_some, via_bind, up_look₂, via_via, up_look, via_pure]
  rfl
theorem up_reason (i x) : (reason (Y := Y) φ S p i x).via (upPlayer n) = reason (Y := Y.longer n) φ S p i x := by
  cases x <;> unfold reason <;> dsimp only <;> try rfl
  case ready =>
    rw [show (anyOf fun x : Party (Y.longer n).ρ → Glaze.Game.Ext × B32 => _ = (across (G := (Y.longer n).G) S fun j =>
      putF3 (ext (x j).1) ++ str (x j).2).flatten) = anyOf fun x : Party Y.ρ → Glaze.Game.Ext × B32 => _ = (across (G := Y.G) S fun j =>
      putF3 (ext (x j).1) ++ str (x j).2).flatten from rfl]
    split <;> first | rfl | exact up_missed ..
  all_goals (repeat' split) <;> first | rfl | exact up_missed .. | (rw [via_map, up_members]; simp only [up_spoilt]; rfl)
theorem up_watched (x y) : (watched (Y := Y) k S p x y).via (upPlayer n) = watched (Y := Y.longer n) k S p x y := by
  cases x <;> rcases y with (_ | _ | _ | _) | _ <;> try rfl
  unfold watched
  dsimp only
  split
  · rw [via_bind, via_each]
    refine congrArg₂ _ (congrArg _ (funext fun a => ?_)) rfl
    rw [via_bind, up_members]
    simp only [via_bind, via_each, up_look₁, up_hashed, via_map, JointTest.challenges]
    rfl
  · rfl

def Watch.shorter (w : Watch (Y.longer n)) : Watch Y := ⟨w.pool, w.coins, w.asked, w.answered⟩
def Notes.shorter (t : Notes (Y.longer n)) : Notes Y := ⟨t.pool, t.ready, t.retired, t.run⟩
theorem listen_up (x) (w : Watch (Y.longer n)) : (fun r => (r.1, r.2.shorter n)) <$> (upListener n x).serve (listen φ k) w =
    (listen φ k x (w.shorter n)).via (upPlayer n) := by
  rcases x with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · rfl
  · rw [upListener, serve_call]
    by_cases hi : HasSigner i S
    swap
    · unfold listen
      dsimp only
      rw [if_pos hi, if_pos (show ¬ HasSigner (Y := Y.longer n) i S from hi)]; rfl
    by_cases hx : ∃ m, x = .start m
    · obtain ⟨m, rfl⟩ := hx
      rw [listen_begun (Y := Y.longer n) φ k hi, listen_begun φ k hi, via_bind, via_call, map_bind]
      refine congrArg _ (funext fun y => congrArg Prog.ret ?_)
      unfold begun
      rw [show opening₁ (Y := Y.longer n) S m = opening₁ S m from rfl]
      rcases opening₁ S m with _ | ⟨id, B⟩
      · rfl
      dsimp only
      by_cases c : ∑ p ∈ insert (id, B) w.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ w.asked.length < Y.Qr
      swap; · rw [if_neg c]; exact (if_neg c).symm
      rw [if_pos c]
      refine .trans ?_ (if_pos c).symm
      by_cases d : B ≠ 0 ∧ Watch.Serves { w with asked := (id, B) :: w.asked } i id S B
      · rw [if_pos d]; refine .trans ?_ (if_pos d).symm; cases y <;> rfl
      · rw [if_neg d]; exact (if_neg d).symm
    rw [listen_later (Y := Y.longer n) φ k hi (by cases x <;> first | exact (hx ⟨_, rfl⟩).elim | exact Bool.false_ne_true),
      listen_later φ k hi (by cases x <;> first | exact (hx ⟨_, rfl⟩).elim | exact Bool.false_ne_true), via_bind, via_call, map_bind]
    refine congrArg _ (funext fun y => ?_)
    unfold later
    by_cases c : ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) w.answered.toFinset).card
    · rw [if_pos c, if_pos (show ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) (w.shorter n).answered.toFinset).card from c)]; rfl
    rw [if_neg c, if_neg (show ¬ ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) (w.shorter n).answered.toFinset).card from c),
      show (w.shorter n).pool = w.pool from rfl]
    cases w.pool i S
    · rfl
    simp only [Option.elim_some, via_bind, via_pure, up_watched, map_bind, map_pure]
    refine congrArg₂ _ (by cases y; exacts [by rw [Option.elim_none, Option.elim_none, via_map, up_reason], rfl])
      (funext fun y => congrArg _ (funext fun q => congrArg Prog.ret ?_))
    split <;> rfl
  · rw [upListener, serve_call]
    unfold listen
    dsimp only
    rw [via_map, via_call, Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => congrArg (Prod.mk r) ?_)
    obtain ⟨x, _⟩ := x
    cases c <;> cases x <;> cases r <;> first | rfl | exact apply_ite (Watch.shorter n) _ _ _
theorem spoken_up : spoken (Y := Y.longer n) φ = spoken (Y := Y) φ := by
  funext ⟨x, o⟩
  rcases x with x | _ | _ | _ | _ | _ | x <;> (try cases x) <;> cases o <;> rfl
theorem carried_up (t : Notes (Y.longer n)) (i S id B x) : carried φ t i S id B x = carried φ (t.shorter n) i S id B x := by
  cases x <;> first | rfl | exact congrArg (Option.map _) (congrArg anyOf (funext fun y => by cases y <;> rfl))
theorem front_up (x) (t : Notes (Y.longer n)) : (fun r => (r.1, r.2.shorter n)) <$> (upPlayer n x).serve (front φ k) t =
    (front φ k x (t.shorter n)).via (upModel n) := by
  rcases x with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · rfl
  swap; · rfl
  rw [upPlayer, serve_call]
  unfold front
  dsimp only
  rw [show HasSigner (Y := Y.longer n) i S = HasSigner i S from rfl, show (t.shorter n).pool = t.pool from rfl]
  split
  · rfl
  split
  · rw [show opening₁ (Y := Y.longer n) S _ = opening₁ S _ from rfl]
    cases opening₁ S _
    · rfl
    refine congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret ?_)
    dsimp only
    rw [apply_ite (Notes.shorter n), spoken_up]; rfl
  · exact congrArg Prog.ret (apply_ite (fun r : Option Bytes × Notes (Y.longer n) => (r.1, r.2.shorter n)) _ _ _)
  · rw [carried_up]
    cases carried φ (t.shorter n) i S _ _ _
    · rfl
    simp only [Option.elim_some]
    split
    · rw [spoken_up]; rfl
    refine congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret ?_)
    dsimp only
    rw [apply_ite (Notes.shorter n), spoken_up]; rfl
  · rfl
def upMending : (y : Common.Threshold.Move Y.S ⊕ MaskAt) → Mending (Y.longer n) (Two Common.Threshold.Move.Reply (fun _ => Response) y)
  | .inl y => (upModel n y).via passOn
  | .inr x => ownMask x
theorem mending_up (key : Party Y.ρ → Party Y.ρ → B32) (x : Common.Threshold.Move Y.S) (t : Marks Y) : (fun r => (r.1, r.2)) <$> (upModel n x).serve (mending (Y := Y.longer n) key) t =
    (mending (Y := Y) key x t).via (upMending n) := by
  rcases x with ((_ | (z | _) | _) | z) | ⟨i, run, _ | ⟨x, os⟩⟩ | _ | _ <;> try rfl
  · cases z <;> rfl
  rw [upModel, serve_call, id_map']
  unfold mending
  dsimp only
  rw [via_bind, show shifted (Y := Y.longer n) = shifted (Y := Y) from funext fun _ => funext fun y => by
      rcases y with y | _ | _ | _ | _ | _ | _ <;> (try cases y) <;> rfl,
    show Marks.next (Y := Y.longer n) = Marks.next (Y := Y) from funext fun _ => funext fun _ => funext fun x => funext fun y => by
      cases x <;> (try rfl) <;> rcases y with y | _ | _ | _ | _ | _ | y <;> (try cases y) <;> rfl]
  refine congrArg _ (funext fun y => ?_)
  cases x <;> try rfl
  rw [via_bind, via_map, up_members]
  rfl
theorem keeps_up (x : Common.Threshold.Move Y.S ⊕ MaskAt) (T : MaskAt → Option Response) : (fun r => (r.1, r.2)) <$> (upMending (Y := Y) n x).serve (Common.keeps (maskLaw (Y.longer n))) T =
    (Common.keeps (V := Common.Threshold.Move.Reply (S := Y.S)) (maskLaw Y) x T).via (upModel n) := by
  rcases x with (z | _ | _ | _) | x <;> try rfl
  rw [upMending, ownMask, serve_call, id_map']
  unfold Common.keeps
  dsimp only
  cases T x <;> rfl

end Refine.Glaze.Play
