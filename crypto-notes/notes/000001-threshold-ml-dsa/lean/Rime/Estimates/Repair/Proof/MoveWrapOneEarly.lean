import Rime.Estimates.Repair.Proof.MoveWrapLow
import Rime.Estimates.Repair.Proof.MoveWrapOneLate
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_via serve_via serve_still leaves_via leaves_serve leaves_fmap leaves_mono bind_congr_leaves via_via via_call serve_bind')
variable {G : Setting} {T : Signer G} [M : Caps] {β : Type}
theorem early_serve (p : Prog (Z3 T) (V3 T) β) :
    (p.via wKeys.route).serve (Hop.under (V3 T) wEarlyHost) () = (·, ()) <$> p.via wEarly := by
  rw [Keygen.serve_via]; exact Keygen.serve_still early_route p

theorem two_early_inr (w : Ora T ⊕ Still.Keygen.Cell G) : wTwo.route (Sum.inr w) = wEarly (T := T) (Sum.inr w) := by
  rcases w with o | c
  · cases o with
    | h x => cases x <;> exact id_map _
    | _ => exact id_map _
  · exact id_map _
omit M in
theorem via_second {Z' : Type} {V' : Z' → Type} {r r' : (z : Z3 T) → Prog Z' V' (V3 T z)}
    (h : ∀ w, r (Sum.inr w) = r' (Sum.inr w)) (p : Still.Keygen.Low T β) :
    (second p : Prog (Z3 T) (V3 T) β).via r = (second p).via r' := by
  simp only [second, Keygen.via_via, Keygen.via_call, h]
theorem first_early (c : Win) : (fFirst 3 T c).via wTwo.route = (fFirst 3 T c).via wEarly := by
  rw [fFirst_eq, Hop.via_bind, Hop.via_bind, via_second two_early_inr]; rfl
theorem last_early (c : Win) (a : Forgery G) (st : Over G × Still.State T) :
    (fLast 3 T c a st).via wTwo.route = (fLast 3 T c a st).via wEarly := by
  rw [fLast_eq]; exact via_second two_early_inr _
omit M in
theorem asks_refused (x : Call T) : Asks Quiet (refused x) := by
  cases x <;> first | trivial | exact asks_below _
theorem moves_unwrap (x : Call T) (s : Over G) : (mhost 3 x s).via unwrap = mhost 2 x s := by
  unfold mhost
  by_cases h : s.lost = true
  · rw [if_pos h, if_pos h]; exact via_quiet keeps_unwrap (asks_map _ (asks_refused x))
  · rw [if_neg h, if_neg h]; exact act_unwrap x s
theorem asks_moves3 (x : Call T) {s : Over G} (hs : Small s) : Asks Low3 (mhost 3 x s) := by
  unfold mhost
  by_cases h : s.lost = true
  · rw [if_pos h]; exact asks_map _ (asks_mono (fun _ => quiet_low) (asks_refused x))
  · rw [if_neg h]; exact asks_act3 x hs
theorem wEarly_wrap {m : ℕ} (hm : m < M.messages) (gid : Dig) (j q : ℕ) (ct : G.W.kem.CT) :
    wEarly (T := T) (Sum.inl (.wrap m gid j q ct)) =
      (call (Sum.inr (.name ⟨m, hm⟩ : WCell G)) : Prog (Z3 T ⊕ WCell G) (Two (V3 T) (WAns G)) Key) >>= fun n =>
        call (Sum.inr (.base n (gid, j, q, ct) : WCell G)) := by
  simp only [wEarly, handle_lt hm]; rfl
theorem wTwo_key' {m : ℕ} (hm : m < M.messages) : wTwo (T := T) (Sum.inl (.key m)) = ⟨.inr (.name ⟨m, hm⟩), id⟩ := by
  simp only [wTwo, handle_lt hm]; rfl
theorem wTwo_key {m : ℕ} (hm : m < M.messages) :
    (wTwo (T := T)).route (Sum.inl (.key m)) = call (Sum.inr (.name ⟨m, hm⟩ : WCell G)) := by
  unfold Relabel.route; rw [wTwo_key' hm]; rfl
omit M in
theorem serve_call' {Z' : Type} {V' : Z' → Type} {τ : Type}
    (H : (y : Still.Call T ⊕ Spot G) → τ → Prog Z' V' (Two Still.Call.Reply Spot.Ans y × τ)) (y : Still.Call T ⊕ Spot G) (t : τ) :
    (call y : Mid T _).serve H t = H y t := by
  show H y t >>= (fun r => Prog.ret (r.1, r.2)) = H y t
  exact bind_pure _
omit M in
theorem serve_congr {Z' : Type} {V' : Z' → Type} {τ : Type} {c : Still.Call T ⊕ Spot G → Prop}
    {H H' : (y : Still.Call T ⊕ Spot G) → τ → Prog Z' V' (Two Still.Call.Reply Spot.Ans y × τ)}
    (hc : ∀ y t, c y → H y t = H' y t) {p : Mid T β} (a : Asks c p) (t : τ) : p.serve H t = p.serve H' t := by
  induction p generalizing t with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (a b) t)
  | ask z k ih => exact congrArg₂ Prog.bind (hc z t a.1) (funext fun r => ih r.1 (a.2 r.1) r.2)
theorem down_early {y : Still.Call T ⊕ Spot G} (hy : Low3 y) (t : Still.State T) :
    (down y t).via wEarly = (unwrap y).serve (fun y t => (down y t).via wTwo.route) t := by
  rcases y with x | c
  · rw [show (unwrap (Sum.inl x) : Mid T _) = call (Sum.inl x) from rfl, serve_call']
    exact (via_second two_early_inr _).symm
  · cases c with
    | key m => exact hy.elim
    | pad m => exact hy.elim
    | wrap m gid j q ct =>
      have hm : m < M.messages := hy
      have e1 : (down (Sum.inr (Spot.key m)) t).via wTwo.route = (·, t) <$>
          (call (Sum.inr (.name ⟨m, hm⟩ : WCell G)) : Prog (Z3 T ⊕ WCell G) (Two (V3 T) (WAns G)) Key) := by
        show (wTwo (T := T)).route (Sum.inl (.key m)) >>= (fun v => Prog.ret (v, t)) = _
        rw [wTwo_key hm]; rfl
      show wEarly (Sum.inl (Spot.wrap m gid j q ct)) >>= (fun v => Prog.ret (v, t)) =
        ((side (.key m) : Mid T Key) >>= fun k => hash (.wrap k gid j q ct)).serve (fun y t => (down y t).via wTwo.route) t
      rw [wEarly_wrap hm, serve_bind', show (side (.key m) : Mid T Key) = call (Sum.inr (Spot.key m)) from rfl, serve_call', e1]
      rfl
    | _ => rfl

omit M in
theorem asks_true (p : Mid T β) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem mhost_small (lv : ℕ) (x : Call T) {s : Over G} (hs : Small s) : Leaves (fun y => Small y.2) (mhost lv x s) := by
  unfold mhost
  by_cases h : s.lost = true
  · rw [if_pos h]; exact leaves_map _ fun _ => hs
  · rw [if_neg h]; exact act_small x hs
theorem nest_small (lv : ℕ) (x : Call T) {s : Over G} (hs : Small s) (t : Still.State T) :
    Leaves (fun r => Small r.2.1) (Law.nest (mhost lv) down x (s, t)) :=
  leaves_fmap (leaves_mono (leaves_serve (c := fun _ => True) (K := fun _ => True) (fun _ _ _ _ => leaves_true _)
    (asks_true _) (mhost_small lv x hs) t trivial) fun _ h => h.1)
theorem nest_early (x : Call T) {s : Over G} (hs : Small s) (t : Still.State T) :
    (Law.nest (mhost 2) down x (s, t)).via wTwo.route = (Law.nest (mhost 3) down x (s, t)).via wEarly := by
  unfold Law.nest
  rw [Hop.via_map, Hop.via_map, Hop.via_serve, Hop.via_serve, ← moves_unwrap, Keygen.serve_via,
    serve_congr (fun y t hy => (down_early hy t).symm) (asks_moves3 x hs)]
theorem early_chance (tl : Tools) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Keyed.early (mayW (G := G)) (fun _ => unif Dig)).chance ((wLayer T c).run A) = (flat 2 T c).chance A := by
  rw [early_box, wLayer, box_layer (J := fun _ _ => True) ((fFirst 3 T c).via wEarly)
    (fun x st => (Law.nest (mhost 3) down x st).via wEarly) (fun a st => (fLast 3 T c a st).via wEarly) ?_ ?_ ?_ A]
  · rw [show (flat 2 T c).chance A = (Game.on law3 (fFirst 3 T c) (Law.nest (mhost 2) down) (fLast 3 T c)).chance A
        from rfl, ← on_relabel tl wTwo wBack two_back two_law _ _ _ A, first_early]
    simp only [last_early]
    refine (on_inv (fun st : Over G × Still.State T => Small st.1) ?_ ?_ ?_ A).symm
    · rw [fFirst_eq]; exact leaves_via _ (leaves_bind (leaves_true _) fun _ _ => ⟨Nat.zero_le _, fun o ho => nomatch ho⟩)
    · rintro x ⟨s, t⟩ hs; exact leaves_via _ (nest_small 2 x hs t)
    · rintro x ⟨s, t⟩ hs; exact nest_early x hs t
  · rw [early_serve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
  · intro x s t _; rw [early_serve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
  · intro a s t _; rw [early_serve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
end Rime.Estimates.Repair.Moves
