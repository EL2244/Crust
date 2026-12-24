import Rime.Estimates.Repair.Proof.MoveWrapTwoStep
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks leaves_mono leaves_fmap leaves_via leaves_serve serve_via via_via via_call)
variable {G : Setting} {T : Signer G} [M : Caps] {β : Type}
def flatPad (T : Signer G) (c : Win) :=
  Game.on law3 (fFirst 3 T c) (Law.nest (fun (x : Call T) s => (mhost 4 x s).via unpad) down) (fLast 3 T c)
theorem mhost_canon (x : Call T) {s : Over G} (hU : Unique s.sent) : (mhost 3 x s).via (canonR s.sent) = (mhost 4 x s).via unpad := by
  unfold mhost
  by_cases h : s.lost = true
  · rw [if_pos h, if_pos h, via_quiet (keeps_canon _) (asks_map _ (asks_refused' x)), via_quiet keeps_unpad (asks_map _ (asks_refused' x))]
  · rw [if_neg h, if_neg h]; exact act_canon x hU
omit M in
theorem canon_route_c (m : ℕ) : (rCanon (T := T)).route (Sum.inl (.wrap m 0 0 0 (canon G).2.2.2)) = call (Sum.inr (m, .inl none)) := by
  unfold Relabel.route
  rw [show rCanon (T := T) (Sum.inl (.wrap m 0 0 0 (canon G).2.2.2)) = ⟨.inr (m, .inl none), id⟩ by simp [rCanon, canon]]; rfl
omit M in
theorem true_route_own {l : List (Sent G)} {m : ℕ} {gid : Dig} {j q : ℕ} {ct : G.W.kem.CT} (h : Own l m (gid, j, q, ct)) :
    (rTrue (T := T) l).route (Sum.inl (.wrap m gid j q ct)) = call (Sum.inr (m, .inl none)) := by
  unfold Relabel.route
  rw [show rTrue (T := T) l (Sum.inl (.wrap m gid j q ct)) = ⟨.inr (m, .inl none), id⟩ by simp [rTrue, nameOf, h]]; rfl
omit M in
theorem true_route_not {l : List (Sent G)} {m : ℕ} {gid : Dig} {j q : ℕ} {ct : G.W.kem.CT} (h : ¬ Own l m (gid, j, q, ct)) :
    (rTrue (T := T) l).route (Sum.inl (.wrap m gid j q ct)) = rCanon.route (Sum.inl (.wrap m gid j q ct)) := by
  unfold Relabel.route
  rw [show rTrue (T := T) l (Sum.inl (.wrap m gid j q ct)) = rCanon (Sum.inl (.wrap m gid j q ct)) by simp [rTrue, rCanon, nameOf, h]]
omit M in
theorem asks_true' (p : Mid T β) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
omit M in
theorem true_canon (l : List (Sent G)) (y : Still.Call T ⊕ Spot G) (t : Still.State T) :
    ((canonR l y).serve down t).via rCanon.route = (down y t).via (rTrue l).route := by
  rcases y with x | c
  · rw [show (canonR l (Sum.inl x) : Mid T _) = call (Sum.inl x) from rfl, serve_one]
    show (second (openHost x t)).via rCanon.route = (second (openHost x t)).via (rTrue l).route
    simp only [second, Keygen.via_via, Keygen.via_call]; rfl
  · cases c with
    | wrap m gid j q ct =>
      by_cases h : Own l m (gid, j, q, ct)
      · rw [show (canonR l (Sum.inr (Spot.wrap m gid j q ct)) : Mid T _) = side (.wrap m 0 0 0 (canon G).2.2.2) from if_pos h,
          side_serve, show down (Sum.inr (Spot.wrap m gid j q ct)) t = (·, t) <$> call (Sum.inl (Spot.wrap m gid j q ct)) from rfl,
          Hop.via_map, Hop.via_map, Keygen.via_call, Keygen.via_call, canon_route_c, true_route_own h]
      · rw [show (canonR l (Sum.inr (Spot.wrap m gid j q ct)) : Mid T _) = side (.wrap m gid j q ct) from if_neg h,
          side_serve, show down (Sum.inr (Spot.wrap m gid j q ct)) t = (·, t) <$> call (Sum.inl (Spot.wrap m gid j q ct)) from rfl,
          Hop.via_map, Hop.via_map, Keygen.via_call, Keygen.via_call, true_route_not h]
    | _ => rfl
theorem nest_canon (x : Call T) {s : Over G} (hU : Unique s.sent) (t : Still.State T) :
    (Law.nest (mhost 3) down x (s, t)).via (rTrue s.sent).route =
      (Law.nest (fun (x : Call T) s => (mhost 4 x s).via unpad) down x (s, t)).via rCanon.route := by
  unfold Law.nest; dsimp only
  rw [Hop.via_map, Hop.via_map, Hop.via_serve, ← mhost_canon x hU, Keygen.serve_via, Hop.via_serve]
  congr 2; funext y t; exact (true_canon s.sent y t).symm
omit M in
theorem second_true (l : List (Sent G)) (p : Still.Keygen.Low T β) :
    (second p : Prog (Z3 T) (V3 T) β).via (rTrue l).route = (second p).via rCanon.route := by
  simp only [second, Keygen.via_via, Keygen.via_call]; rfl
theorem mhost_unique (lv : ℕ) (x : Call T) {s : Over G} (hU : Unique s.sent) : Leaves (fun y => Unique y.2.sent) (mhost lv x s) := by
  unfold mhost
  by_cases h : s.lost = true
  · rw [if_pos h]; exact leaves_map _ fun _ => hU
  · rw [if_neg h]; exact act_unique x hU
theorem canon_chance (tl : Tools) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Game.on (laws law3 rlaw) ((fFirst 3 T c).via (rTrue []).route)
        (fun x st => (Law.nest (mhost 3) down x st).via (rTrue st.1.sent).route)
        fun a st => (fLast 3 T c a st).via (rTrue st.1.sent).route).chance A = (flatPad T c).chance A := by
  rw [flatPad, ← on_relabel tl rCanon rBack canon_back canon_law _ _ _ A]
  rw [show (fFirst 3 T c).via (rTrue []).route = (fFirst 3 T c).via rCanon.route by
      rw [fFirst_eq, Hop.via_bind, Hop.via_bind, second_true]; rfl,
    show (fun a st => (fLast 3 T c a st).via (rTrue st.1.sent).route) = (fun a st => (fLast 3 T c a st).via rCanon.route) from
      funext fun a => funext fun st => by rw [fLast_eq, second_true]]
  refine on_inv (fun st : Over G × Still.State T => Unique st.1.sent) ?_ ?_ ?_ A
  · rw [fFirst_eq]; exact leaves_via _ (leaves_bind (leaves_true _) fun _ _ => fun a ha => by simp [over0] at ha)
  · rintro x ⟨s, t⟩ hU
    exact leaves_via _ (leaves_fmap (leaves_mono (leaves_serve (c := fun _ => True) (K := fun _ => True)
      (fun _ _ _ _ => leaves_true _) (asks_true' _) (mhost_unique 3 x hU) t trivial) fun _ h => h.1))
  · rintro x ⟨s, t⟩ hU; exact nest_canon x hU t
end Rime.Estimates.Repair.Moves.Wrap
