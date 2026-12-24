import Glaze.Game.Proof.Capped.Cap
import JointTest.Proof.Near
/-! # The forger with requests is the forger of the core, with at most one request for each attempt -/
noncomputable section
namespace Glaze.Game.Capped
open Common hiding Vec
open Common.KeyOnly JointTest JointTest.Proof Classical Function
open Finset hiding image

section
variable {Q W V α β σ X : Type} {R : Q → Type} {Y : X → Type} {G : W → Prop}
theorem drawn_lift (d : W → PMF V) (p : Prog Q R α) : drawn d (lift p) = p := by
  rw [drawn, lift, via_via]; exact (congrArg p.via (funext fun x => via_call ..)).trans (via_self p)
variable (G) in
/-- At most `n` requests, each meeting `G`, and a result that meets `P` with the count that is left. -/
def Tidy : Asks R W V α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw _ k, n, P => ∀ b, Tidy (k b) n P
  | .ask (.inl _) k, n, P => ∀ r, Tidy (k r) n P
  | .ask (.inr w) k, n, P => G w ∧ 1 ≤ n ∧ ∀ v, Tidy (k v) (n - 1) P
theorem Tidy.bind {p : Asks R W V α} {f : α → Asks R W V β} {P : β → ℕ → Prop} :
    ∀ {n}, Tidy G p n (fun a m => Tidy G (f a) m P) → Tidy G (p >>= f) n P := by
  induction p with
  | ret a => exact id
  | draw l k ih => exact fun h b => ih b (h b)
  | ask x k ih =>
    rcases x with x | w
    · exact fun h r => ih r (h r)
    · exact fun h => ⟨h.1, h.2.1, fun v => ih v (h.2.2 v)⟩
theorem Tidy.imp {p : Asks R W V α} {P P' : α → ℕ → Prop} (e : ∀ a m, P a m → P' a m) : ∀ {n}, Tidy G p n P → Tidy G p n P' := by
  induction p with
  | ret a => exact e a _
  | draw l k ih => exact fun h b => ih b (h b)
  | ask x k ih =>
    rcases x with x | w
    · exact fun h r => ih r (h r)
    · exact fun h => ⟨h.1, h.2.1, fun v => ih v (h.2.2 v)⟩
theorem tidy_lift {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (l : Leaves (P · n) p) : Tidy G (lift p : Asks R W V α) n P := by
  induction p with
  | ret a => exact l
  | draw _ k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun r => ih r (l r)
theorem Tidy.calls {p : Asks R W V α} {P} : ∀ {n}, Tidy G p n P → Law.Calls Sum.isRight p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun h b _ => ih b (h b)
  | ask x k ih =>
    rcases x with x | w
    · exact fun h => ⟨Nat.zero_le _, fun r => ih r (h r)⟩
    · exact fun h => ⟨h.2.1, fun v => ih v (h.2.2 v)⟩
theorem Tidy.only {p : Asks R W V α} {P} : ∀ {n}, Tidy G p n P → Only (fun x => ∀ w, x = .inr w → G w) p := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun h b _ => ih b (h b)
  | ask x k ih =>
    rcases x with x | w
    · exact fun h => ⟨fun _ e => (nomatch e), fun r => ih r (h r)⟩
    · exact fun h => ⟨fun _ e => Sum.inr.inj e ▸ h.1, fun v => ih v (h.2.2 v)⟩
theorem tidy_serve {H : (x : X) → σ → Asks R W V (Y x × σ)} (I : σ → ℕ → Prop) (step : ∀ x s n, I s n → Tidy G (H x s) n fun r => I r.2)
    (p : Prog X Y α) : ∀ s n, I s n → Tidy G (p.serve H s) n fun _ _ => True := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun s n h b => ih b s n h
  | ask x k ih => exact fun s n h => Tidy.bind (p := H x s) ((step x s n h).imp fun r m e => ih r.1 r.2 m e)
end

variable {T : JointTest.Test} (N : JointTest.Test.Counts) (o : T.Open) (k : Public)
theorem route_via {σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {F : Type → Type} {seen : σ → T.Seen} {new : T.Team → σ}
    {no : (x : T.Act) → F x.Reply} (run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)) (g : (x : Q) → Prog Q' R' (R x)) (a x s) :
    (T.route N seen new no run a x s).via g = T.route N seen new no (fun x z => (run x z).via g) a x s := by
  cases e : s.1 a with
  | none => rw [route_none e, route_none e]; rfl
  | some z => rw [route_some e, route_some e, via_ite, via_map]; rfl
theorem drawn_fake (L : ℕ) (x : T.Act) (z : T.Plan) : drawn (fun w => T.tilted w.1 w.2.1 w.2.2) (fake o L k x z) =
    (T.fake o L k x z).via fun ct => call (List.ofFn ct) := by
  cases x
  case toss e =>
    rw [fake]
    split_ifs with c
    · rw [JointTest.Test.fake, if_pos c]; rfl
    · rw [JointTest.Test.fake, if_neg c, drawn, via_bind, via_bind]
      refine congrArg₂ _ (drawn_lift ..) (funext fun ⟨p, y⟩ => ?_)
      cases p <;> rfl
  all_goals exact drawn_lift ..
theorem drawn_asking (A : T.Player (Bytes × Sig)) : drawn (fun w => T.tilted w.1 w.2.1 w.2.2) (asking N A o k) = T.forger N A o k := by
  rw [drawn, asking, via_map, via_serve]
  refine congrArg (fun h => Prod.fst <$> (A o).serve h _) (funext₂ fun x s => ?_)
  rcases x with x | u | ⟨a, x⟩
  · exact drawn_lift ..
  · exact drawn_lift ..
  · rw [host, via_bind, route_via]
    refine congrArg₂ _ ?_ (funext fun r => ?_)
    · show _ = (T.route (F := (· × Writes)) N (·.toSeen) (fun A => { team := A }) (fun x => (x.refuse, [])) (T.fake o N.L k) a x s.1).via _
      rw [route_via]
      exact congrArg (fun run => T.route (F := (· × Writes)) N _ _ _ run a x s.1) (funext₂ (drawn_fake o k N.L))
    · rw [via_bind]; exact congrArg₂ _ (drawn_lift ..) rfl

/-- One request is due until the toss. -/
def due : Option T.Plan → ℕ
  | none => 1
  | some z => if z.tossed = none then 1 else 0
def dues (s : ℕ → Option T.Plan) : ℕ := ∑ a ∈ range N.a, due (s a)
theorem dues_update {s : ℕ → Option T.Plan} {a : ℕ} (ha : a < N.a) (z) : dues N (update s a z) + due (s a) = dues N s + due z := by
  have m := mem_range.2 ha
  rw [dues, dues, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, update_self,
    sum_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)]]
  omega
theorem tidy_fake (L : ℕ) (x : T.Act) (z : T.Plan) (h : z.toSeen.Allows x) (n r : ℕ) (le : due (some z) + r ≤ n) :
    Tidy (fun w => Fit w.2.2) (fake o L k x z) n fun y m => due (some y.2) + r ≤ m := by
  cases x with
  | start A => exact h.elim
  | toss e =>
    have one : 1 + r ≤ n := by simpa [due, h.1] using le
    rw [fake]
    split_ifs with c
    · exact fun ω => show due (some { z with tossed := some (e, ω) }) + r ≤ n by simp [due]; omega
    · obtain ⟨b, e1, -, l⟩ := picking_over (t := T.tilted) k
      rw [e1]
      refine Tidy.bind (tidy_lift (leaves_via (leaves_seq (f := pure) l fun ⟨p, y⟩ hp => ?_) _ |> fun q => by rwa [bind_pure] at q))
      cases p with
      | none => exact fun ⟨ω, v⟩ => show due (some { z with tossed := some (e, ω), ahead := some ⟨none, y, v⟩ }) + r ≤ n by simp [due]; omega
      | some p =>
        exact ⟨hp p rfl, by omega, fun ⟨ω, v⟩ =>
          show due (some { z with tossed := some (e, ω), ahead := some ⟨some p, y, v⟩ }) + r ≤ n - 1 by simp [due]; omega⟩
  | draw i tw => exact fun _ => le
  | last i tw msg shift =>
    refine tidy_lift (leaves_via ?_ _)
    exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => le
  | score i c =>
    refine tidy_lift (leaves_via ?_ _)
    rw [JointTest.Test.fake]; split_ifs
    · exact leaves_seq (leaves_all _) fun _ _ => le
    · exact le
  | release π => exact le
theorem tidy_asking (A : T.Player (Bytes × Sig)) : Tidy (fun w => Fit w.2.2) (asking N A o k) N.a fun _ _ => True := by
  refine Tidy.bind (p := (A o).serve (host o N k) _) (f := fun r => .ret r.1)
    (tidy_serve (H := host o N k) (fun s n => Low N s.1.1 ∧ dues N s.1.1 ≤ n) (fun x s n h => ?_) (A o) _ _
      ⟨fun _ _ => rfl, by simp [dues, due]⟩)
  rcases x with x | u | ⟨a, x⟩
  · exact tidy_lift (leaves_seq (leaves_all _) fun _ _ => h)
  · exact h
  rw [host]
  refine Tidy.bind (Tidy.imp (P := fun r m => Low N r.2.1 ∧ dues N r.2.1 ≤ m)
    (fun r m e => Tidy.bind (tidy_lift (leaves_seq (f := pure) (leaves_all _) (fun _ _ => e) |> fun q => by rwa [bind_pure] at q))) ?_)
  cases e : s.1.1 a with
  | none =>
    rw [route_none e]
    show Low N _ ∧ dues N _ ≤ n
    split_ifs with l
    · refine ⟨low_update h.1 l _, ?_⟩
      cases x
      case start B => have := dues_update N (s := s.1.1) l (some { team := B }); simp only [e, due, if_true] at this; dsimp only; omega
      all_goals have := dues_update N (s := s.1.1) l none; rw [e] at this; dsimp only; omega
    · exact h
  | some z =>
    have l : a < N.a := not_le.1 fun l => by rw [h.1 a l] at e; cases e
    rw [route_some e]
    split_ifs with c
    · have le : due (some z) ≤ dues N s.1.1 := e ▸ single_le_sum (f := fun a => due (s.1.1 a)) (fun _ _ => Nat.zero_le _) (mem_range.2 l)
      refine Tidy.bind (f := fun r => .ret _) ((tidy_fake o k N.L x z c.1 n (dues N s.1.1 - due (some z)) (by omega)).imp
        fun r m y => ⟨low_update h.1 l _, ?_⟩)
      have := dues_update N (s := s.1.1) l (some r.2)
      rw [e] at this
      show dues N (update s.1.1 a (some r.2)) ≤ m
      omega
    · exact h
theorem opens : Opens := fun _ N A o k => ⟨drawn_asking N o k A, (tidy_asking N o k A).calls⟩

end Glaze.Game.Capped
