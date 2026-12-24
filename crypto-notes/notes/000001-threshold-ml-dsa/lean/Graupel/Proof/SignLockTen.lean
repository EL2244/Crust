import Graupel.Proof.HideAll
import Graupel.Proof.SignLockParts
import Graupel.Proof.SignLockServe
import Graupel.Proof.SignPlan
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Gains Nothing onBelow)
open Graupel (Key)
open Graupel.Lock (Stage)
variable {C : Caps} {E : Engine}

abbrev seeds : Hide.Setup :=
  { Name := Name × Fin 128, O := Bytes ⊕ (_ : Name × Seed) × LockTag, Stream := Fine
    VO := Two (fun _ => Out) fun _ => LockMatrix, νO := laws (fun _ => unif Out) fun _ => unif LockMatrix }
abbrev HideReply := Two (Hide.Call.Reply seeds) Nothing
def upHide : (z : Inner) → Prog _ HideReply z.Ans
  | .inl (.h y) => call (Sum.inl (Hide.Call.ora (S := seeds) (.inl (.inl y))))
  | .inl (.hide τ j sd) => call (Sum.inl (Hide.Call.ora (S := seeds) (.inr ((τ, j), sd))))
  | .inr c => call (Sum.inl (Hide.Call.ora (S := seeds) (.inl (.inr c))))
def place : Hide.Ora seeds → Inner
  | .inl (.inl y) => .inl (.h y)
  | .inl (.inr c) => .inr c
  | .inr c => .inl (.hide c.1.1 c.1.2 c.2)
def same : (z : Hide.Ora seeds) → (place z).Ans → z.Ans seeds | .inl (.inl _) | .inl (.inr _) | .inr _ => id
def route (z : Hide.Ora seeds) : Prog Inner Inner.Ans (z.Ans seeds) := same z <$> call (place z)
theorem place_inj : Injective place := by
  rintro ((_ | _) | ⟨⟨_, _⟩, _⟩) ((_ | _) | ⟨⟨_, _⟩, _⟩) e <;> cases e <;> rfl
variable (C E)
def sending (k : Holder) : Code HideReply Inner.Ans E.Block (Fin 8) Unit Cover where
  ora := reading upHide
  hash := read upHide
  more := fresh C E
  split x b := image k.pk.A <$> sample (dither E x b)
  opens x mu b set := .draw values fun o => arm E (read upHide set) b x.k k.s k.γ o >>= written E upHide k x mu b set o
  closes x h := .ask (.inl (.send (x.τ, x.j) (decide (Released x h)))) fun r =>
    (·, raised h.2.2 + (r.map (·.2)).getD 0) <$>
      sample (if Released x h then placed C (x.ask ((r.bind (·.1)).getD 0)) 0 else unif _)
def shown (shut : seeds.Name → Hide.X seeds Fine) (x : Close) (h : Held) : Prog Inner Inner.Ans x.Value :=
  if Released x h then .draw (unif Key) fun sd => .ask (.inl (.hide x.τ x.j sd)) fun t =>
    (·, raised h.2.2 + t) <$> sample (placed C (x.ask sd) 0)
  else (shut (x.τ, x.j)).via route >>= fun t => (·, raised h.2.2 + t) <$> sample (unif _)
variable {C E} (shut : seeds.Name → Hide.X seeds Fine)
abbrev routed (x : Hide.Call seeds) (l : List seeds.Name) := (Hide.serve seeds shut x l).via route
def Spent (_ : ℕ) (g : Stages) (l : List seeds.Name) : Prop := ∀ p ∈ l, g p.1 = .over
theorem spent_put {n m g l} (j : Spent n g l) {a y} (h : g a ≠ .over) {i : DecidableEq Name} :
    Spent m (@update _ _ i g a y) l := fun p hp => (@update_of_ne _ _ i _ _ (fun e : p.1 = a => h (e ▸ j p hp)) ..).trans (j p hp)
theorem sending_follows (k : Holder) :
    Follows C (sending C E k) (late C E k (shown C shut)) (down (routed shut)) fun n g l => Spent n g l ∧ k = k := by
  have kept (u) {β : Type} (p : Prog Inner Inner.Ans β) : (p.via upHide).serve (down (routed shut)) u = (·, u) <$> p :=
    (serve_kept (r' := call) (by rintro ((_ | _) | _) <;> rfl) p).trans (congrArg _ (via_self p))
  refine ⟨fun s z u => ?_, fun s y u => ?_, fun x n s u => ?_, fun x b u => rfl,
    fun n g u a j new => ⟨spent_put j.1 (by rw [new]; nofun), rfl⟩, fun n g l x mu b set j new _ => ?_,
    fun n g l x c a z j ready => ?_⟩
  · exact (congrArg (Prog.serve _ · u) (reading_via upHide s z)).trans (kept ..)
  · exact (congrArg (Prog.serve _ · u) (read_via upHide s y)).trans (kept ..)
  · exact (congrArg (Prog.serve _ · u) (fresh_via upHide s x n)).trans (kept ..)
  · have e : (sending C E k).opens x mu b set = ((late C E k (shown C shut)).opens x mu b set).via upHide := by
      simp only [late, Hop.via_bind, Hops.Keygen.via_sample, arm_via, ← read_via, ← written_via]; rfl
    rw [e, kept]
    exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => ⟨spent_put j.1 (by rw [new]; nofun), rfl⟩⟩
  · have new : (x.τ, x.j) ∉ l := fun m => by have := j.1 _ m; rw [ready] at this; cases this
    have e : ((sending C E k).closes x (c, a, z)).serve (down (routed shut)) l =
        (·, (x.τ, x.j) :: l) <$> shown C shut x (c, a, z) := by
      show routed shut (.send (x.τ, x.j) (decide (Released x (c, a, z)))) l >>= _ = _
      by_cases r : Released x (c, a, z) <;>
        simp only [routed, Hide.serve, shown, if_neg new, r, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
      · rfl
      · rw [Hop.via_map, bind_map_left, _root_.map_bind]; rfl
    rw [e]
    refine ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => ⟨fun p hp => ?_, rfl⟩⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact update_self ..
    · exact spent_put (m := n) j.1 (by rw [ready]; nofun) p hp
theorem shown_real (g x h) :
    fixed g (shown C (fun n => Prod.snd <$> Hide.drawn seeds n) x h) = fixed g (unlocked C call false x h) := by
  by_cases r : Released x h <;> simp only [shown, unlocked, r, if_true, if_false, Bool.false_eq_true, false_and] <;> rfl
theorem shown_ideal (g x h) :
    fixed g (shown C (fun _ => sample (unif Fine)) x h) = fixed g (unlocked C call true x h) := by
  by_cases r : Released x h <;> simp only [shown, unlocked, r, if_true, if_false, not_true, not_false_eq_true, and_self,
    and_false]
  · rfl
  refine (PMF.bind_comm ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_const ..).symm)
  exact (PMF.bind_map (unif Fine) (raised h.2.2 + ·) fun t => .pure (y, t)).symm.trans
    (congrArg (PMF.bind · _) (Hide.masks Fine _))
theorem calls_opens {mark : Hide.Call seeds ⊕ Empty → Bool} {d : ℕ} (u : ∀ z, Law.Calls mark (upHide z) d) (k x mu b s) :
    Law.Calls mark ((sending C E k).opens x mu b s) (16 * d + d) :=
  fun _ _ => calls_add (calls_arm s u ..) fun _ => calls_written s u k x mu b _ _
end Graupel.Proof.Sign.Boxed
