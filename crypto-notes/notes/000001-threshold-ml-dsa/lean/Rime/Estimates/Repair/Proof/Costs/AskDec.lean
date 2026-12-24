import Common.Hops.Proof.LawComp
import Rime.Estimates.Proof.Costs.AskTop
import Rime.Estimates.Repair.Proof.Costs.AskKem
import Rime.Estimates.Repair.Proof.Costs.AskServe
import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTop
open Common.Hop Rime.Estimates.Costs Rime.Estimates.Repair.Still.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
open Rime.Estimates.Costs (leaves_through leaves_imp leaves_serve spends_and Pays run_pays)
section
variable {Q Q' τ α β : Type} {R : Q → Type} {R' : Q' → Type} {H : (y : Q) → τ → Prog Q' R' (R y × τ)}
export Rime.Estimates.Costs (Tri Tri.bind)
theorem tri_keep {S : τ → Prop} (u : ∀ y t, S t → Leaves (S ·.2) (H y t)) {p : OptionT (Prog Q R) α} {P : α → Prop} (h : Gives P p)
    {P' : α → τ → Prop} (i : ∀ a t, P a → S t → P' a t) : Tri H S p P' :=
  fun _ s => leaves_imp (Costs.leaves_serve u h s) fun _ v a e => i a _ (v.1 a e) v.2
end
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {Q' : Type} {R' : Q' → Type}
theorem claim_run (s : Up T) (x : RecoveryData G) (g : Group G) : Gives (fun o => ∀ R' ∈ o, ∃ R ∈ s.run, R'.ms = R.ms) (Still.Keygen.claim s x g) := by
  unfold Still.Keygen.claim; split
  · rename_i R e
    have := (Option.filter_eq_some_iff.1 e).1
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
    all_goals exact fun _ e => ⟨R, this, by cases e; rfl⟩
  · exact gives_pure fun _ e => nomatch e
theorem adopt_run (p : Description G) (q : Party G) (s : Up T) (x : RecoveryData G) (l : List (Still.Offer G)) :
    Gives (fun y => ∀ R' ∈ y.2.run, ∃ R ∈ s.run, R'.ms = R.ms) (Still.Keygen.adopt p q s x l) := by
  unfold Still.Keygen.adopt
  refine gives_any fun _ => gives_bind (claim_run ..) fun o u => ?_
  cases o
  · exact gives_any fun _ => gives_map fun _ R e => ⟨R, e, rfl⟩
  · exact gives_any fun _ => gives_pure u
variable
  {H : (y : Keygen.Op T) → Box' T → Prog Q' R' (y.Reply × Box' T)} (keeps : ∀ ms y t, Fixed ms t → Leaves (Fixed ms ·.2) (H y t))
  (star : ∀ ms t, Leaves (fun r => r.1.isSome → Fixed ms r.2) (H (.star ms) t))
include keeps
theorem tied_keeps (run : Option (Still.Keygen.Run G)) (y t) (h : Tied run t) : Leaves (Tied run ·.2) (H y t) := by
  cases run with
  | none => exact leaves_imp (leaves_true _) fun _ _ _ e => nomatch e
  | some R => exact leaves_imp (keeps R.ms y t (h R rfl)) fun _ u _ e => by cases e; exact u
include star
theorem found_tied (i m) (s : Up T) (V e) (I) : Tri H I (Still.Keygen.found i m s V e) fun o t => Tied o.2 t := by
  have any {α : Type} (p : W T α) (J) : Tri H J p fun _ _ => True := fun _ _ => leaves_imp (leaves_true _) fun _ _ _ _ => trivial
  unfold Still.Keygen.found; dsimp only; split
  · generalize hm : (fun j => if j = i then m else s.firsts.idxOf (j, e j)) = ms
    refine (any _ _).bind fun _ => Tri.bind (P := fun _ t => Fixed ms t) (fun t _ => leaves_bind (star ms t) fun y u a v =>
      u (Option.isSome_iff_exists.2 ⟨a, v⟩)) fun _ => tri_keep (P := fun o : Key × Option (Still.Keygen.Run G) => ∀ R ∈ o.2, R.ms = ms) (keeps ms)
        (gives_any fun _ => gives_any fun _ => gives_pure fun _ v => by cases v; rfl) fun o t u v R w => u R w ▸ v
  · exact (any _ _).bind fun _ => (any _ _).bind fun _ t _ _ v => by cases v; exact fun _ w => nomatch w
theorem step_tied (p i m) (s : Up T) (x y) : Tri H (Tied s.run) (Still.Keygen.step C' ld p i m s x y) fun o t => Tied o.2.2 t := by
  have same {α : Type} (run) (q : W T α) : Tri H (Tied run) q fun _ t => Tied run t := tri_keep (tied_keeps keeps run) (gives_true q) fun _ _ _ v => v
  refine step_cases s x y (Tri H (Tied s.run) · fun o t => Tied o.2.2 t) (fun mine e b _ => (same _ _).bind fun _ =>
    Tri.bind (P := fun o t => Tied o.2.2.2 t) ?_ fun _ _ u _ v => by cases v; exact u)
    (fun q u => tri_keep (tied_keeps keeps _) u fun o t v w R' e => let ⟨R, a, b⟩ := v.2 R' e; b ▸ w R a) fun q u t v => ?_
  · unfold Still.Keygen.replyOne
    refine (same _ _).bind fun _ => (same _ _).bind fun _ => ?_
    have last (c : Key) (run : Option (Still.Keygen.Run G)) (V₁ ek) : Tri H (Tied run) (do
        let x : SecondEntry G := ⟨ek, c⟩
        let sig ← text (T := T) i m do identitySign 0 "round" (← Repair.H (.round V₁ 2 (number i) (← Repair.H (.entry (.two x))))) (← Repair.H (.draw 0 V₁ .sig))
        pure (x, sig, V₁, run.map fun R => if R.ms i = m then { R with two := update R.two i (some x) } else R)) fun o t => Tied o.2.2.2 t :=
      (same _ _).bind fun _ t w _ v => by
        cases v
        intro R' e
        obtain ⟨R, a, rfl⟩ := Option.map_eq_some_iff.1 e
        have := w R a
        split <;> exact this
    dsimp only; split
    · exact (found_tied keeps star _ _ _ _ _ _).bind fun ⟨c, run⟩ => last c run _ _
    · exact Tri.bind (P := fun o t => Tied o.2 t) (tri_keep (tied_keeps keeps _) (gives_map (P' := fun o => o.2 = s.run) fun _ => rfl)
        fun _ _ u v => u ▸ v) fun ⟨c, run⟩ => last c run _ _
  · show Leaves _ ((q.run.bind _).serve H t)
    rw [Law.serve_bind]
    refine leaves_bind (u t v) fun | (some a, s), w => w | (none, s), _ => ?_
    exact leaves_imp (Costs.leaves_serve (S := fun _ => True) (fun _ _ _ => leaves_true _) (gives_quit (P := fun _ => False)) trivial)
      fun _ w a e => (w.1 a e).elim
theorem serve_tied (x : Still.Call T) (s : Up T) (t) (h : Tied s.run t) : Leaves (fun y => Tied y.1.2.run y.2) ((serve C' ld r x s).serve H t) := by
  have k {β : Type} {p : Mid T (β × Up T)} (u : Leaves (fun y => ∀ R' ∈ y.2.run, ∃ R ∈ s.run, R'.ms = R.ms) p) :
      Leaves (fun y => Tied y.1.2.run y.2) (p.serve H t) :=
    leaves_imp (Costs.leaves_serve (tied_keeps keeps s.run) u h) fun _ v R' e => let ⟨R, a, b⟩ := v.1 R' e; b ▸ v.2 R a
  have z : ∀ R' ∈ s.run, ∃ R ∈ s.run, R'.ms = R.ms := fun R e => ⟨R, e, rfl⟩
  cases x with
  | ora y => exact k (leaves_map _ fun _ => z)
  | name p => exact k (by show ∀ R' ∈ _, _; dsimp only; split <;> exact z)
  | start i => rw [serve]; split; split; exacts [k (leaves_map _ fun _ => z), h, h]
  | step m y =>
    rw [serve]; split
    · refine Law.serve_bind .. ▸ leaves_bind (P := fun o : Option (Message G × Option (Run G) × Option (Still.Keygen.Run G)) × Box' T =>
          (∀ a ∈ o.1, Tied a.2.2 o.2) ∧ Tied s.run o.2) ?_ fun
        | (some a, _), u => u.1 a rfl
        | (none, _), u => leaves_imp (Costs.leaves_serve (P := fun y => y.2.run = s.run) (tied_keeps keeps s.run) (leaves_map _ fun _ => rfl) u.2)
          fun _ v => v.1 ▸ v.2
      rename_i p i b _ _
      have u := step_tied (C' := C') (ld := ld) keeps star p i m s b y t h
      have v := Costs.leaves_serve (tied_keeps keeps s.run) (leaves_true (Still.Keygen.step C' ld p i m s b y).run) h
      generalize (Still.Keygen.step C' ld p i m s b y).run.serve H t = q at u v
      induction q with
      | ret a => exact ⟨u, v.2⟩
      | draw d f ih => exact fun c => ih c (u c) (v c)
      | ask d f ih => exact fun c => ih c (u c) (v c)
    · exact h
  | recover i y =>
    rw [serve]; split; split
    exacts [k (leaves_bind (next_recover s y) fun | some a, u => (u a rfl).2 | none, _ => leaves_map _ fun _ => z), h, h]
  | request n l y => rw [serve]; split; exacts [k (leaves_map _ fun _ => z), k (leaves_map _ fun _ => z), h]
  | away i y => rw [serve]; split; exacts [k (leaves_map _ fun _ => z), h]
  | spare n o q => exact h
  | adopt y q l =>
    rw [serve]; split; split
    exacts [k (leaves_bind (adopt_run ..) fun | some a, u => u a rfl | none, _ => z), h, h]
omit star
def pending (i₀ : ℕ) (l : List (Party G × Option (Run G))) : ℕ := if ∀ x ∈ l[i₀]?, 2 ≤ stage x.2 then 2 * (G.n - 1) else 0
omit keeps in
theorem dec_step (i₀ : Fin G.W.qRun) (x : Still.Call T) (s : Up T) (m : ℕ) : Law.Spends (opens i₀ s.run) (serve C' ld r x s)
    (pending i₀ s.insts + m) fun y j => pending i₀ y.2.insts + m ≤ j := by
  rcases serve_moves (a := opens i₀ s.run) ⟨fun {y} e => by cases y <;> first | exact le_rfl | cases e⟩
    (fun n => if n = i₀ then 1 else 0)
    (fun n _ => by by_cases e : n = i₀ <;> simp [opens, e]) s (fun R e i _ _ _ => by
      split
      · exact Bool.toNat_le _
      · rename_i b; rw [show opens i₀ s.run (.take i _ _ _) = false from decide_eq_false fun u => b (u R e)]; exact le_rfl) x
    with u | ⟨n, j, b, e, u⟩
  · refine Pass.spends_up u (Nat.zero_le _) fun y _ _ v l => le_trans (Nat.add_le_add_right ?_ _) (Nat.le.intro (Nat.add_comm .. ▸ l))
    rcases v with v | ⟨-, z, w⟩
    · rw [v]
    · rw [w]; unfold pending
      by_cases c : (i₀ : ℕ) < s.insts.length
      · rw [List.getElem?_append_left c]
      · rw [if_pos (show ∀ x ∈ s.insts[(i₀ : ℕ)]?, 2 ≤ stage x.2 by simp [List.getElem?_eq_none (not_lt.1 c)])]; split <;> omega
  · have c : ∀ o, stage o < stage (some b) → pending i₀ (s.insts.set n (j, o)) + 2 * spend G (if n = i₀ then 1 else 0) b ≤ pending i₀ s.insts := by
      intro o l
      unfold pending
      by_cases d : n = i₀
      · subst d
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, e]
        simp only [Option.mem_def, Option.some.injEq, forall_eq', if_true]
        generalize stage o = v at l ⊢
        cases b <;> simp [spend, stage] at l ⊢ <;> (try split_ifs) <;> omega
      · rw [List.getElem?_set_ne d, if_neg d]; cases b <;> simp [spend]
    have := c none (by cases b <;> simp [stage])
    exact Pass.spends_up u (by omega) fun y _ _ ⟨o, v, w⟩ l => by have := c o v; rw [w]; omega
omit keeps in
theorem alone_serve {α I' Q'' α'' : Type} {R'' : Q'' → Type} (L : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) I' R'' α'')
    (p : Mid T α) (t : L.σ) : (alone p).serve (L.inner Nothing) t = p.serve (fun y t => right (V₀ := Nothing) (L.host y t)) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b t)
  | ask y f ih => exact congrArg (Prog.bind _) (funext fun y => ih y.1 y.2)
omit keeps in
theorem kem_host (i₀ : Fin G.W.qRun) {run : Option (Still.Keygen.Run G)} {t : Box' T} (y : Keygen.Op T) (h : Tied run t) :
    Law.Calls (onBelow (isDec i₀)) ((kemAnswer C' ld y t).via toPairing) (opens i₀ run y).toNat := by
  simpa using calls_via (k := 1) (kem_calls i₀ y h) fun z => by simpa using pairing_calls i₀ z
omit keeps in
theorem pending_le (i₀ : ℕ) (l : List (Party G × Option (Run G))) : pending i₀ l ≤ 2 * (G.n - 1) := by unfold pending; split <;> omega
omit keeps in
theorem decaps_still (c : Win) (j) (i₀ : Fin G.W.qRun) (A : (Party G → Option G.W.identity.VK) → Prog (Still.Call T) Still.Call.Reply (Forgery G)) (y) :
    Law.Calls (fun _ => true) ((toPair G.W.kem (G.n ^ 2) j i₀).run ((toKem T c C' ld).run ((upper C' ld T r).run A)) y) (2 * (G.n - 1)) := by
  let H (y : Keygen.Op T) (t : Box' T) := right (V₀ := Nothing) ((toKem T c C' ld).host y t)
  have keeps ms y t (h : Fixed ms t) : Leaves (Fixed ms ·.2) (H y t) := Shape.leaves_right (leaves_through (kem_fixed y h) _)
  have star ms t : Leaves (fun r => r.1.isSome → Fixed ms r.2) (H (.star ms) t) := Shape.leaves_right (leaves_through (star_fixed ms t) _)
  have pays run : Pays H (opens i₀ run) (onBelow (isDec i₀)) (Tied run) fun _ => 0 := fun y t m h =>
    Pass.spends_up (spends_of (Shape.calls_right (kem_host i₀ y h)) (tied_keeps keeps run y t h)) (by omega)
      fun _ _ _ u l => ⟨u, by beta_reduce at l ⊢; omega⟩
  have q : Quiet (opens (T := T) i₀ none) := ⟨fun {y} e => by cases y <;> first | exact le_rfl | cases e⟩
  have z : Pays ((toKem T c C' ld).inner Nothing) (onBelow (opens i₀ none)) (onBelow (isDec i₀)) (fun _ => True) fun _ => 0 := fun
    | .inl y, t, m, _ => (pays none y t m fun _ e => nomatch e).imp fun _ _ u => ⟨trivial, u.2⟩
    | .inr e, _, _, _ => e.elim
  have one := fun k => run_pays ((upper C' ld T r).comp (toKem T c C' ld)) (a := fun _ => false) (c := isDec i₀)
    (Inv := fun s : Up T × Box' T => Tied s.1.run s.2) (Φ := fun s : Up T × Box' T => pending i₀ s.1.insts) (n := 0) (n₀ := 2 * (G.n - 1))
    (fun _ _ _ => Law.spends_map.2 ((z.serve (d := 2 * (G.n - 1)) (N := 2 * (G.n - 1)) ((ends_quiet q).1 ()) trivial (by simp)).imp
      fun w _ ⟨_, u, _, l⟩ => ⟨fun _ e => (nomatch u.2 ▸ e), (pending_le ..).trans (by omega)⟩))
    (fun x (s : Up T × Box' T) m h => ?_) (fun b s _ => Law.calls_bind.2 ((z.serve (d := 0) (Law.calls_iff.1 ((ends_quiet q).2 b s.1)) trivial
      (by simp)).imp fun _ _ _ => Law.calls_mono (Shape.calls_right (side_zero _ _)) (Nat.zero_le _))) (fun i => Shape.calls_none (A i)) k
  · rw [composes] at one
    have := run_pays (toPair G.W.kem (G.n ^ 2) j i₀) (a := isDec i₀) (c := fun _ => true) (Inv := fun _ => True) (Φ := fun _ => 0) (n₀ := 0)
      (fun _ _ _ => ⟨trivial, le_rfl⟩) (fun x ⟨_, _, _, _, _⟩ m _ => ?_) (fun _ _ _ => trivial) one y
    · simpa using this
    · cases x <;> simp only [toPair]
      · exact ⟨trivial, by omega⟩
      · split_ifs <;> first | exact ⟨trivial, by omega⟩ | exact fun _ _ => ⟨trivial, by omega⟩
      · split_ifs with a b
        exacts [⟨trivial, by omega⟩, ⟨by simp [isDec, b], fun _ => ⟨trivial, by simp [isDec, b]⟩⟩, ⟨trivial, by omega⟩]
  · refine Law.spends_map.2 ?_
    show Law.Spends _ ((alone (serve C' ld r x s.1)).serve ((toKem T c C' ld).inner Nothing) s.2) _ _
    have e := alone_serve (toKem T c C' ld) (serve C' ld r x s.1) s.2
    have u := spends_and ((pays s.1.run).serve (d := 0) (N := false.toNat + pending i₀ s.1.insts + m) (dec_step (C' := C') (ld := ld) (r := r) i₀ x s.1 m) h
      (by simp)) (serve_tied keeps star x s.1 s.2 h)
    exact (e ▸ u :).imp fun w _ ⟨⟨_, u, _, l⟩, v⟩ => ⟨v, u.trans (by omega)⟩
omit keeps in
theorem decaps [Caps] : Decaps := fun G T c C' ld r j i A y => by
  show Law.Calls _ ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (((Moves.toStill T).comp (upper C' ld T r)).run A)) y) _
  rw [composes]
  exact decaps_still c j i _ y
end Rime.Estimates.Repair.Costs
