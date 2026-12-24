import Rime.BoundSessions.Proof.LateKeys.Calls
import Rime.BoundSessions.Statement.ForgerRows
import Rime.Proof.Costs.AskTop
open Common.Hop Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.BoundSessions.Keygen
open Rime.Keygen (alone)
open Rime.Keygen.Shape (Gives few_then few_first few_else few_map few_ite few_mapM few_discard few_fail few_lift gives_any gives_pure gives_fail gives_stop gives_ite gives_map gives_over gives_bind gives_true gives_sure)
open Rime.BoundSessions.Keygen.Shape (gives_must)
open Rime.Costs (Within few_bind few_max few_elim few_list few_lists zero_pure zero_fail spends_and Pays run_pays leaves_serve leaves_through leaves_imp Tri tri_keep)
section
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
def isRequest : Keygen.Op T → Bool | .request .. => true | _ => false
def isStar : Keygen.Op T → Bool | .star _ => true | _ => false
def isTries : Keygen.Op T → Bool | .tries => true | _ => false
def Frame (x : Keygen.Op T) (s s' : Box' T) : Prop := (isStar x ∨ s'.star = s.star) ∧ (isRequest x ∨ s'.log = s.log ∧ s'.links = s.links) ∧
  (isTries x ∨ s'.piece = s.piece)
theorem act_frame (x : Keygen.Op T) : Gives (fun r => Frame x s r.2) (act C' ld lv s x) := by
  cases x
  case deal m x =>
    unfold act
    refine gives_must fun _ => ?_
    dsimp only
    split_ifs
    all_goals first
      | exact gives_bind (P := Frame (.deal m x) s) (gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩) fun _ u => gives_map fun _ => u
      | exact gives_sure (gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩)
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩ | exact ⟨.inl rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩
      | exact ⟨.inr rfl, .inl rfl, .inr rfl⟩ | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inl rfl⟩
end
section
variable {G : Setting} {T : Signer G} {α : Type} {C' : PieceSet G} {ld : Party G} {ms : Party G → ℕ} {t : Box' T}
theorem side_none {Q : Type} {R : Q → Type} (c : Q → Bool) (p : Low T α) : Law.Calls (onBelow c) (kemSide (R := R) p) 0 :=
  calls_via (k := 0) (_root_.Rime.Keygen.Shape.calls_none p) fun _ => calls_call _ le_rfl
def Fixed (ms : Party G → ℕ) (t : Box' T) : Prop := t.lost ∨ t.won ∨ t.star = some ms
theorem refuse_fixed (lv : ℕ) (y : Keygen.Op T) (h : Fixed ms t) : Leaves (Fixed ms ·.2) (refuse C' ld lv t y) := by
  unfold refuse; split_ifs with e
  · exact h
  have s : t.star = some ms := (h.resolve_left fun a => e (.inl a)).resolve_left fun a => e (.inr a)
  by_cases b : isStar y = false
  · exact leaves_bind (act_frame C' ld lv t y) fun
      | some a, u => .inr (.inr (((u a rfl).1.resolve_left (by simp [b])).trans s)) | none, _ => .inl rfl
  · cases y <;> first | exact absurd rfl b | skip
    have : Gives (fun _ => False) (act C' ld lv t (.star ‹_›)) := by
      rw [act]; exact gives_must fun u => by rw [s] at u; cases u.1
    exact leaves_bind this fun | some a, u => (u a rfl).elim | none, _ => .inl rfl
theorem answer_fixed (lv : ℕ) (y : Keygen.Op T) (h : Fixed ms t) : Leaves (Fixed ms ·.2) (Keygen.answer C' ld lv y t) := by
  cases y
  case pub => exact leaves_map _ fun _ => h
  all_goals exact refuse_fixed lv _ h
theorem kem_star (y : Keygen.Op T) (b : isStar y = false) : Gives (fun r => r.2.star = t.star) (kemAct C' ld t y) := by
  have side {β : Type} {P : β → Prop} {q : Act T β} (u : Gives P q) : Gives P (OptionT.mk (kemSide q.run) : OptionT (KemLow T) β) :=
    leaves_through u _
  cases y
  case ek => rw [kemAct]; exact gives_ite (fun _ => gives_map fun _ => rfl) fun _ => gives_fail
  case dec => rw [kemAct]; exact gives_ite (fun _ => gives_map fun _ => rfl) fun _ => gives_fail
  case send =>
    rw [kemAct]; split
    · refine gives_ite (fun _ => gives_any fun _ => side ?_) fun _ => gives_fail
      unfold sendRest
      repeat' first
        | with_reducible first
          | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
        | dsimp only | split
      all_goals rfl
    · exact gives_fail
  case take =>
    rw [kemAct]; split
    · exact gives_ite (fun _ => gives_map fun _ => rfl) fun _ => gives_fail
    · exact gives_fail
  all_goals exact side (leaves_imp (act_frame C' ld 3 t _) fun _ u a e => (u a e).1.resolve_left (by simp [b]))
theorem kem_fixed (y : Keygen.Op T) (h : Fixed ms t) : Leaves (Fixed ms ·.2) (kemAnswer C' ld y t) := by
  have k (y : Keygen.Op T) (b : isStar y = false) : Leaves (Fixed ms ·.2) (kemRefuse C' ld t y) := by
    unfold kemRefuse; split_ifs with e
    · exact h
    have s : t.star = some ms := (h.resolve_left fun a => e (.inl a)).resolve_left fun a => e (.inr a)
    exact leaves_bind (kem_star y b) fun | some a, u => .inr (.inr ((u a rfl).trans s)) | none, _ => .inl rfl
  cases y
  case ek => exact k _ rfl
  case dec => exact k _ rfl
  case send => exact k _ rfl
  case take => exact k _ rfl
  all_goals exact leaves_through (answer_fixed 3 _ h) _
theorem star_fixed (ms : Party G → ℕ) (t : Box' T) : Leaves (fun r => r.1.isSome → Fixed ms r.2) (kemAnswer C' ld (.star ms) t) := by
  refine leaves_through (p := refuse C' ld 3 t (.star ms)) ?_ _
  unfold refuse; split_ifs
  · exact fun e => nomatch e
  have : Gives (fun r => r.2.star = some ms) (act C' ld 3 t (.star ms)) := by rw [act]; exact gives_any fun _ => gives_pure rfl
  exact leaves_bind this fun | some a, u => fun _ => .inr (.inr (u a rfl)) | none, _ => fun e => nomatch e
variable (i₀ : Fin G.W.qRun)
def isDec : Pairing G.W.kem (Fin G.W.qRun) → Bool | .dec n _ => n = i₀ | _ => false
def asksDec : KemAsk G ⊕ Ora T ⊕ Cell G → Bool | .inl (.dec m _) => m = i₀ | _ => false
def opens (run : Option (Keygen.Run G)) : Keygen.Op T → Bool | .dec m _ => m = i₀ | .take j .. => ∀ R ∈ run, R.ms j = i₀ | _ => false
def Tied (run : Option (Keygen.Run G)) (t : Box' T) : Prop := ∀ R ∈ run, Fixed R.ms t
theorem pairing_calls (z : KemAsk G ⊕ Ora T ⊕ Cell G) : Law.Calls (onBelow (isDec i₀)) (toPairing z) (asksDec i₀ z).toNat := by
  rcases z with (m | ⟨m, ct⟩ | ⟨m, a, j⟩) | z <;> simp only [toPairing]
  · split; exacts [_root_.Rime.Keygen.Shape.calls_map (calls_call _ le_rfl), _root_.Rime.Keygen.Shape.calls_map (side_none _ _)]
  · split
    · exact calls_call _ (by simp [isDec, asksDec, Fin.ext_iff])
    · exact _root_.Rime.Keygen.Shape.calls_map (Law.calls_mono (side_none _ _) (Nat.zero_le _))
  · split; exacts [calls_call _ le_rfl, trivial]
  · exact calls_call _ (Nat.zero_le _)
theorem side_dec (p : Low T α) : Law.Calls (asksDec i₀) (kemSide p : KemLow T α) 0 :=
  calls_via (k := 0) (_root_.Rime.Keygen.Shape.calls_none p) fun _ => calls_call _ le_rfl
theorem kem_calls {run : Option (Keygen.Run G)} (y : Keygen.Op T) (h : Tied run t) :
    Law.Calls (asksDec i₀) (kemAnswer C' ld y t) (opens i₀ run y).toNat := by
  have k (y : Keygen.Op T) {n : ℕ} (u : ¬ (t.lost ∨ t.won) → _root_.Rime.Keygen.Shape.Few (asksDec i₀) n (kemAct C' ld t y)) :
      Law.Calls (asksDec i₀) (kemRefuse C' ld t y) n := by
    unfold kemRefuse; split_ifs with e
    exacts [trivial, _root_.Rime.Keygen.Shape.calls_map (u e)]
  cases y
  case ek => exact k _ fun _ => by rw [kemAct]; exact few_ite (fun _ => few_map (calls_call _ le_rfl)) fun _ => trivial
  case dec => exact k _ fun _ => by rw [kemAct]; exact few_ite (fun _ => few_map (calls_call _ le_rfl)) fun _ => trivial
  case send =>
    refine k _ fun _ => ?_
    rw [kemAct]; split
    · exact few_ite (fun _ => few_then (calls_call _ le_rfl) fun _ => side_dec ..) fun _ => trivial
    · trivial
  case take j i V ct =>
    refine k _ fun e => ?_
    rw [kemAct]; split
    · rename_i n s
      refine few_ite (fun _ => few_map ?_) fun _ => trivial
      split
      · exact Law.calls_mono (side_dec ..) (Nat.zero_le _)
      · refine few_first (calls_call _ ?_) fun _ => few_lift (side_dec ..)
        by_cases b : n = i₀
        · have : opens (T := T) i₀ run (.take j i V ct) = true := decide_eq_true fun R u => by
            have v : t.star = some R.ms := ((h R u).resolve_left fun a => e (.inl a)).resolve_left fun a => e (.inr a)
            unfold starAt at s; split_ifs at s
            rw [v] at s; exact (Option.some.inj (Option.filter_eq_some_iff.1 s).1).trans b
          rw [this]; exact Bool.toNat_le _
        · simp [asksDec, b]
    · trivial
  all_goals exact side_dec ..
end
section
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {Q' : Type} {R' : Q' → Type}
  {H : (y : Keygen.Op T) → Box' T → Prog Q' R' (y.Reply × Box' T)} (keeps : ∀ ms y t, Fixed ms t → Leaves (Fixed ms ·.2) (H y t))
  (star : ∀ ms t, Leaves (fun r => r.1.isSome → Fixed ms r.2) (H (.star ms) t))
include keeps
theorem tied_keeps (run : Option (Keygen.Run G)) (y t) (h : Tied run t) : Leaves (Tied run ·.2) (H y t) := by
  cases run with
  | none => exact leaves_imp (leaves_true _) fun _ _ _ e => nomatch e
  | some R => exact leaves_imp (keeps R.ms y t (h R rfl)) fun _ u _ e => by cases e; exact u
include star
theorem found_tied (i m) (s : Up T) (V e) (I) : Tri H I (found i m s V e) fun o t => Tied o.2 t := by
  have any {α : Type} (p : W T α) (J) : Tri H J p fun _ _ => True := fun _ _ => leaves_imp (leaves_true _) fun _ _ _ _ => trivial
  unfold found; dsimp only; split
  · generalize hm : (fun j => if j = i then m else s.firsts.idxOf (j, e j)) = ms
    refine (any _ _).bind fun _ => Tri.bind (P := fun _ t => Fixed ms t) (fun t _ => leaves_bind (star ms t) fun y u a v =>
      u (Option.isSome_iff_exists.2 ⟨a, v⟩)) fun _ => tri_keep (P := fun o : Key × Option (Keygen.Run G) => ∀ R ∈ o.2, R.ms = ms) (keeps ms)
        (gives_any fun _ => gives_any fun _ => gives_pure fun _ v => by cases v; rfl) fun o t u v R w => u R w ▸ v
  · exact (any _ _).bind fun _ => (any _ _).bind fun _ t _ _ v => by cases v; exact fun _ w => nomatch w
theorem step_tied (p i m) (s : Up T) (x y) : Tri H (Tied s.run) (Keygen.step C' ld p i m s x y) fun o t => Tied o.2.2 t := by
  have same {α : Type} (run) (q : W T α) : Tri H (Tied run) q fun _ t => Tied run t := tri_keep (tied_keeps keeps run) (gives_true q) fun _ _ _ v => v
  refine step_cases s x y (Tri H (Tied s.run) · fun o t => Tied o.2.2 t) (fun mine e b _ => (same _ _).bind fun _ =>
    Tri.bind (P := fun o t => Tied o.2.2.2 t) ?_ fun _ _ u _ v => by cases v; exact u)
    (fun q u => tri_keep (tied_keeps keeps _) u fun o t v w R' e => let ⟨R, a, b⟩ := v.2 R' e; b ▸ w R a) fun q u t v => ?_
  · unfold replyOne
    refine (same _ _).bind fun _ => (same _ _).bind fun _ => ?_
    have last (c : Key) (run : Option (Keygen.Run G)) (V₁ ek) : Tri H (Tied run) (do
        let x : SecondEntry G := ⟨ek, c⟩
        let sig ← text (T := T) i m do identitySign 0 "round" (← BoundSessions.H (.round V₁ 2 (number i) (← BoundSessions.H (.entry (.two x))))) (← BoundSessions.H (.draw 0 V₁ .sig))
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
    exact leaves_imp (leaves_serve (S := fun _ => True) (fun _ _ _ => leaves_true _) (gives_quit (P := fun _ => False)) trivial)
      fun _ w a e => (w.1 a e).elim
theorem serve_tied (x : Call T) (s : Up T) (t) (h : Tied s.run t) : Leaves (fun y => Tied y.1.2.run y.2) ((serve C' ld r x s).serve H t) := by
  have k {β : Type} {p : Mid T (β × Up T)} (u : Leaves (fun y => ∀ R' ∈ y.2.run, ∃ R ∈ s.run, R'.ms = R.ms) p) :
      Leaves (fun y => Tied y.1.2.run y.2) (p.serve H t) :=
    leaves_imp (leaves_serve (tied_keeps keeps s.run) u h) fun _ v R' e => let ⟨R, a, b⟩ := v.1 R' e; b ▸ v.2 R a
  have z : ∀ R' ∈ s.run, ∃ R ∈ s.run, R'.ms = R.ms := fun R e => ⟨R, e, rfl⟩
  cases x with
  | ora y => exact k (leaves_map _ fun _ => z)
  | name p => exact k (by show ∀ R' ∈ _, _; dsimp only; split <;> exact z)
  | start i => rw [serve]; split; split; exacts [k (leaves_map _ fun _ => z), h, h]
  | step m y =>
    rw [serve]; split
    · refine Law.serve_bind .. ▸ leaves_bind (P := fun o : Option (Message G × Option (Run G) × Option (Keygen.Run G)) × Box' T =>
          (∀ a ∈ o.1, Tied a.2.2 o.2) ∧ Tied s.run o.2) ?_ fun
        | (some a, _), u => u.1 a rfl
        | (none, _), u => leaves_imp (leaves_serve (P := fun y => y.2.run = s.run) (tied_keeps keeps s.run) (leaves_map _ fun _ => rfl) u.2)
          fun _ v => v.1 ▸ v.2
      rename_i p i b _ _
      have u := step_tied (C' := C') (ld := ld) keeps star p i m s b y t h
      have v := leaves_serve (tied_keeps keeps s.run) (leaves_true (Keygen.step C' ld p i m s b y).run) h
      generalize (Keygen.step C' ld p i m s b y).run.serve H t = q at u v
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
omit star
def pending (i₀ : ℕ) (l : List (Party G × Option (Run G))) : ℕ := if ∀ x ∈ l[i₀]?, 2 ≤ stage x.2 then 2 * (G.n - 1) else 0
omit keeps in
theorem dec_step (i₀ : Fin G.W.qRun) (x : Call T) (s : Up T) (m : ℕ) : Law.Spends (opens i₀ s.run) (serve C' ld r x s)
    (pending i₀ s.insts + m) fun y j => pending i₀ y.2.insts + m ≤ j := by
  rcases serve_moves (g := 0) (a := opens i₀ s.run) ⟨fun {y} e => by cases y <;> first | exact le_rfl | cases e⟩
    ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩ (fun n => if n = i₀ then 1 else 0)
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
  · have c : ∀ o, stage o < stage (some b) → pending i₀ (s.insts.set n (j, o)) + 2 * spend G 0 (if n = i₀ then 1 else 0) b ≤ pending i₀ s.insts := by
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
theorem kem_host (i₀ : Fin G.W.qRun) {run : Option (Keygen.Run G)} {t : Box' T} (y : Keygen.Op T) (h : Tied run t) :
    Law.Calls (onBelow (isDec i₀)) ((kemAnswer C' ld y t).via toPairing) (opens i₀ run y).toNat := by
  simpa using calls_via (k := 1) (kem_calls i₀ y h) fun z => by simpa using pairing_calls i₀ z
omit keeps in
theorem pending_le (i₀ : ℕ) (l : List (Party G × Option (Run G))) : pending i₀ l ≤ 2 * (G.n - 1) := by unfold pending; split <;> omega
end
theorem decapsLate : DecapsLate := fun G T c C' ld r j i₀ A y => by
  let H (y : Keygen.Op T) (t : Box' T) := right (V₀ := Nothing) ((toKem T c C' ld).host y t)
  have keeps ms y t (h : Fixed ms t) : Leaves (Fixed ms ·.2) (H y t) := _root_.Rime.Keygen.Shape.leaves_right (leaves_through (kem_fixed y h) _)
  have star ms t : Leaves (fun r => r.1.isSome → Fixed ms r.2) (H (.star ms) t) := _root_.Rime.Keygen.Shape.leaves_right (leaves_through (star_fixed ms t) _)
  have pays run : Pays H (opens i₀ run) (onBelow (isDec i₀)) (Tied run) fun _ => 0 := fun y t m h =>
    Pass.spends_up (spends_of (_root_.Rime.Keygen.Shape.calls_right (kem_host i₀ y h)) (tied_keeps keeps run y t h)) (by omega)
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
      (by simp)).imp fun _ _ _ => Law.calls_mono (_root_.Rime.Keygen.Shape.calls_right (side_none _ _)) (Nat.zero_le _))) (fun i => _root_.Rime.Keygen.Shape.calls_none (A i)) k
  · rw [composes] at one
    have := run_pays (Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j i₀) (a := isDec i₀) (c := fun _ => true) (Inv := fun _ => True) (Φ := fun _ => 0) (n₀ := 0)
      (fun _ => ⟨trivial, le_rfl⟩) (fun x ⟨_, _, _, _⟩ m _ => ?_) (fun _ _ _ => trivial) one y
    · simpa using this
    · cases x <;> simp only [Tool.Hyb.toPairLate]
      · split_ifs
        · exact ⟨trivial, by omega⟩
        · exact ⟨Nat.zero_le _, fun _ => ⟨trivial, by simp⟩⟩
      · split_ifs <;> first | exact ⟨trivial, by omega⟩ | exact fun _ _ => ⟨trivial, by omega⟩ |
          exact ⟨Nat.zero_le _, fun _ _ _ => ⟨trivial, by simp⟩⟩
      · split_ifs with a b
        · exact ⟨trivial, by omega⟩
        · exact ⟨by simp [isDec, b], fun _ => ⟨trivial, by simp [isDec, b]⟩⟩
        · exact ⟨Nat.zero_le _, fun _ => ⟨trivial, by simp [isDec, b]⟩⟩
  · refine Law.spends_map.2 ?_
    show Law.Spends _ ((alone (serve C' ld r x s.1)).serve ((toKem T c C' ld).inner Nothing) s.2) _ _
    have e := alone_serve (toKem T c C' ld) (serve C' ld r x s.1) s.2
    have u := spends_and ((pays s.1.run).serve (d := 0) (N := false.toNat + pending i₀ s.1.insts + m) (dec_step (C' := C') (ld := ld) (r := r) i₀ x s.1 m) h
      (by simp)) (serve_tied keeps star x s.1 s.2 h)
    exact (e ▸ u :).imp fun w _ ⟨⟨_, u, _, l⟩, v⟩ => ⟨v, u.trans (by omega)⟩
end Rime.BoundSessions.Costs
