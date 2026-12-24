import Graupel.Proof.SignLockParts
import Graupel.Proof.SignLockServe
import Graupel.Proof.TwoSignPlan
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Call Caps Close Cover Given Held Holder InCode InReply Inner Mode Output Tries code hosting late read reading)
export Graupel (SlotField)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Boxed
export Graupel.Proof.Sign.Boxed (Follows Over Stages bare_on calls_forges down left left_start on_drop serve_idle serve_left serve_map serve_ready)
end Graupel.Proof.Two.Sign.Boxed
noncomputable section
namespace Graupel.Proof.Two.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Layer Nothing onBelow)
variable {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {C : Caps} {E : Engine}

variable (C E)
def begun : Prog Q R (Given × Holder × Tries E.Block × Cover) :=
  (fun k => (k.given, k, Sign.Tries.start, fun _ => none)) <$> sample (holders E)
def triedBy (code : Holder → InCode E) : Game Given InReply Output :=
  .on Inner.dist (begun E) (hosting C code (·.pk)) fun o s => (code s.1).forges s.1.pk o s.2
theorem tried_eq (m : Mode) : tried C E m = triedBy C E (code C E m) := by
  simp only [tried, decide_true, Bool.and_true, id_map']; rfl
def layer (code : Over E R') : Layer Given InReply Output Unit R' Bool :=
  ⟨Holder × Tries E.Block × Cover, Empty, Nothing, fun e => e.elim, fun _ => begun E, hosting C code (·.pk),
    fun o s => (code s.1).forges s.1.pk o s.2⟩
variable {C E}
theorem follows_on {code : Over E R'} {code' : Holder → InCode E} (f : Prog Inner Sign.Inner.Ans (Unit × τ))
    (H : (y : Q') → τ → Prog Inner Sign.Inner.Ans (R' y × τ)) (fix : Holder → τ → Holder) (J : ℕ → Stages → τ → Prop)
    (key : ∀ k u, (fix k u).pk = k.pk)
    (F : ∀ k u, Follows C (code k) (code' (fix k u)) (down H) fun n g u' => J n g u' ∧ fix k u' = fix k u)
    (first : Alike (f >>= fun y => (fun r => (r.1, fix r.2.1 y.2, r.2.2)) <$> begun E) (begun E))
    (start : Leaves (fun y => J 0 (fun _ => .new) y.2) f) (B) :
    (Game.on Inner.dist f H fun b _ => pure b).chance ((layer C E code).run B) = (triedBy C E code').chance B := by
  rw [layer, bare_on]
  refine on_drop (fun s => (fix s.1.1 s.2, s.1.2)) (fun s => J s.1.2.1.used.length s.1.2.1.stage s.2) ?_ ?_
    (fun x s j => ?_) (fun o s _ => ?_) B
  · rw [_root_.map_bind]; exact first
  · exact leaves_bind start fun y j _ => j
  · obtain ⟨a, b⟩ := (F s.1.1 s.2).serve (pk := s.1.1.pk) x s.1.2 s.2 ⟨j, rfl⟩
    simp only [hosting, serve_map, Functor.map_map, key]
    refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
    rw [← a, Functor.map_map]
    exact bind_congr_leaves b fun r e => congrArg (fun k => Prog.ret (r.1.1, k, r.1.2)) e.2
  · rw [(F s.1.1 s.2).forges, key, bind_map_left]; exact bind_pure _
theorem closes_congr {closes closes' : Holder → (x : Close) → Held → Prog Inner Sign.Inner.Ans x.Value}
    (h : ∀ g k x y, fixed g (closes k x y) = fixed g (closes' k x y)) (B) :
    (triedBy C E fun k => late C E k (closes k)).chance B = (triedBy C E fun k => late C E k (closes' k)).chance B := by
  have : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
  have step (g x s) : fixed g (hosting C (fun k => late C E k (closes k)) (·.pk) x s) =
      fixed g (hosting C (fun k => late C E k (closes' k)) (·.pk) x s) := by
    obtain ⟨k, t, s⟩ := s
    rcases x with z | x | x | x
    · rfl
    · rfl
    · rfl
    by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := r
      simp only [hosting, serve_ready _ _ r, fixed_map]
      exact congrArg _ (congrArg _ (h ..))
    · simp only [hosting, serve_idle _ _ r]
  refine le_antisymm (on_le _ (fun _ => Eq) ?_ ?_ ?_ B) (on_le _ (fun _ => Eq) ?_ ?_ ?_ B)
  · exact fun g F F' u => avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ F F' rfl u; rw [step]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g o s _ rfl; exact le_rfl
  · exact fun g F F' u => avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ F F' rfl u; rw [step]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g o s _ rfl; exact le_rfl
theorem layer_own {code : Over E R'} {mark : Q' ⊕ Empty → Bool} {d a w n : ℕ}
    (hh : ∀ k s y, Law.Calls mark ((code k).hash s y) d) (hm : ∀ k x n s, Law.Calls mark ((code k).more x n s) 0)
    (hs : ∀ k x b, Law.Calls mark ((code k).split x b) 0) (ho : ∀ k x mu b s, Law.Calls mark ((code k).opens x mu b s) a)
    (hc : ∀ k x h, Law.Calls mark ((code k).closes x h) w) (room : C.tries * (2 * d + a + w) + 6 * d ≤ n) (B) :
    (layer C E code).Own Sign.Call.isOra mark B n := by
  have mine (p : Prog (Call Inner (Fin 8)) InReply Output) : ∀ s k, left C d a w s.2.1 ≤ k →
      (layer C E code).Mine Sign.Call.isOra mark p s k := by
    induction p with
    | ret o => exact fun s k u => Law.calls_mono (calls_forges (hh _) ..) ((Nat.le_add_left ..).trans u)
    | draw q f ih => exact fun s k u b _ => ih b s k u
    | ask x f ih =>
      intro s k u; by_cases hx : x.isOra = true
      · exact (if_pos hx).mpr fun r => ih r s k u
      · exact (if_neg hx).mpr (Law.spends_map.2 ((serve_left (hh _) (hm _) (hs _) (ho _) (hc _) x s.2 k hx u).imp
          fun r j l => ih r.1 _ j l))
  exact fun _ _ _ => mine _ _ _ (left_start.trans_le room)
theorem layer_profile {code : Over E R'} {o' : Q' → Bool} {up : (z : Inner) → Prog (Q' ⊕ Empty) (Two R' Nothing) z.Ans}
    (e : ∀ k, (code k).ora = reading up) (h : ∀ z k, Weigh o' k (up z) k) :
    (layer C E code).Profile Sign.Call.isOra o' id := fun x s hx => by
  rcases x with z | _ | _
  · refine ⟨reading up s.2.2 z, ?_, fun k => ?_⟩
    · show _ <$> _ <$> (code s.1).ora s.2.2 z = _
      rw [e, Functor.map_map]; rfl
    · rcases z with (y | _) | _
      · show Weigh o' k (read up s.2.2 y) k
        unfold read; cases s.2.2 y
        exacts [h .., trivial]
      all_goals exact h ..
  all_goals cases hx
end Graupel.Proof.Two.Sign.Boxed
