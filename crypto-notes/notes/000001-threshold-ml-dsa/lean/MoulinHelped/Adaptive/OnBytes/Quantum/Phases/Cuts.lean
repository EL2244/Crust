import MoulinHelped.Adaptive.OnBytes.Quantum.Phases.Statement
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountAll
import MoulinHelped.Adaptive.OnBytes.Proof.RingFair
/-! # The falls of the adversary bound the cuts of the player -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Phased
open Classical Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking
open MoulinHelped.Adaptive.OnBytes.Linking.Count MoulinHelped.Adaptive.OnBytes.Linking.Over
open _root_.Adaptive.Tables (Box)
open Quantum (Tree Regs)
open Quantum.Phases (Tree.Cuts)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

/-! ## Trees -/
theorem full (m : ℕ) (o : Fin (m + 1)) : o ∈ (unif (Fin (m + 1))).support := by simp [unif]
theorem calls_after {c : Q → Bool} {p : Prog Q R β} {f : β → Tree S Q R α} {n : ℕ}
    (h : Law.Spends c p n fun b m => Law.Calls c (f b).skel m) : Law.Calls c (Quantum.after p f).skel n := by
  induction p generalizing n with
  | ret a => exact h
  | draw d g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_more {c : Q → Bool} {p : Prog Q R β} {n m : ℕ} {P : β → Prop} (h : Law.Spends c p n fun a _ => P a) (l : n ≤ m) :
    Law.Spends c p m fun a j => P a ∧ m - n ≤ j := by
  induction p generalizing n m with
  | ret a => exact ⟨h, Nat.sub_le ..⟩
  | draw d g ih => exact fun b hb => ih b (h b hb) l
  | ask x g ih => exact ⟨h.1.trans l, fun r => (ih r (h.2 r) (by omega)).imp fun a j u => ⟨u.1, by have := h.1; have := u.2; omega⟩⟩
theorem calls_serve {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {fin : α → σ → Prog Q' R' β} (Inv : σ → Prop)
    (step : ∀ x s, Inv s → Law.Spends c' (h x s) (c x).toNat fun r _ => Inv r.2) (last : ∀ a s, Law.Calls c' (fin a s) 0)
    (t : Tree S Q R α) : ∀ s n, Inv s → Law.Calls c t.skel n → Law.Calls c' (t.serve h fin s).skel n := by
  induction t with
  | ret a => exact fun s n _ _ => calls_after (Law.spends_of_calls (last a s) (Nat.zero_le _) fun _ _ _ => trivial)
  | draw p k ih => exact fun s n i u b hb => ih b s n i (u b hb)
  | ask x k ih => exact fun s n i u => calls_after ((spends_more (step x s i) u.1).imp fun r m v => ih r.1 r.2 m v.1 (Law.calls_mono (u.2 r.1) v.2))
  | act m op k ih => exact fun s n i u o ho => ih o s n i (u o ho)
  | layer l f k ih => exact ih
theorem calls_cut {c c₀ : Q → Bool} {a : α} (t : Tree S Q R α) : ∀ m n, Law.Calls c t.skel n → Law.Calls c (t.cut c₀ a m).skel n := by
  induction t with
  | ret a => exact fun _ _ _ => trivial
  | draw p k ih => exact fun m n u b hb => ih b m n (u b hb)
  | ask x k ih =>
    intro m n u
    simp only [Tree.cut]
    split_ifs
    exacts [trivial, ⟨u.1, fun r => ih r _ _ (u.2 r)⟩, ⟨u.1, fun r => ih r _ _ (u.2 r)⟩]
  | act m op k ih => exact fun j n u o ho => ih o j n (u o ho)
  | layer l f k ih => exact ih
section
variable {cut touch : Q → Prop}
/-- The program makes no call that meets P. -/
def Never (P : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ f => ∀ b, Never P (f b) | .ask x f => ¬ P x ∧ ∀ r, Never P (f r)
theorem Never.bind {P : Q → Prop} {γ : Type} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Never P p) (h' : ∀ b, Never P (f b)) : Never P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw d g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem cuts_uncut {p : Prog Q R β} {f : β → Tree S Q R α} {F : ℕ} (h : Never cut p) (u : ∀ b fr, Tree.Cuts cut touch (f b) fr F) :
    ∀ fr, Tree.Cuts cut touch (Quantum.after p f) fr F := by
  induction p with
  | ret a => exact u a
  | draw d g ih => exact fun fr b _ => ih b (h b) fr
  | ask x g ih => intro fr; simp only [Quantum.after, Tree.Cuts]; rw [if_neg fun e => h.1 e.1]; exact fun r => ih r (h.2 r) _
theorem cuts_untouched {p : Prog Q R β} {f : β → Tree S Q R α} {F : ℕ} (h : Never touch p) (u : ∀ b, Tree.Cuts cut touch (f b) false F) :
    Tree.Cuts cut touch (Quantum.after p f) false F := by
  induction p with
  | ret a => exact u a
  | draw d g ih => exact fun b _ => ih b (h b)
  | ask x g ih =>
    simp only [Quantum.after, Tree.Cuts]
    rw [if_neg fun e => Bool.false_ne_true e.2, decide_eq_false h.1]
    exact fun r => ih r (h.2 r)
end

/-! ## From calls of ML-KEM to the box -/
variable {T : Type} {RT : T → Type} {k : Kit G}
def ringFall : RingCall G → Bool | .fall _ => true | _ => false
theorem hash_uncut (x : (box k).Place × (box k).X) : Never Box.Exposure (hashAt x : ToBox k RT Stream) :=
  ⟨fun e => e.elim (fun ⟨_, e⟩ => nomatch e) (fun ⟨_, e⟩ => nomatch e), fun _ => trivial⟩
theorem senders (h : Party G) (l : List (Spot k)) : Never (Box.strings · = true)
    (l.mapM fun e => if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] : ToBox k RT (List Bytes)) := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    rw [List.mapM_cons]
    refine Never.bind ?_ fun _ => ih.bind fun _ => trivial
    split_ifs
    exacts [⟨Bool.false_ne_true, fun _ => trivial⟩, trivial]
theorem cuts_box (t : Tree S (RingCall G ⊕ T) (Two RingCall.Reply RT) Bool) : ∀ (b : Book k) F fr, Law.Calls (onBelow ringFall) t.skel F →
    Tree.Cuts Box.Exposure (Box.strings · = true) (t.serve Book.answer (fun a _ => pure a) b) fr F := by
  induction t with
  | ret a => exact fun _ _ _ _ => trivial
  | draw p f ih => exact fun b F fr u y hy => ih y b F fr (u y hy)
  | act m op f ih => exact fun b F fr u o => ih o b F fr (u o (full m o))
  | layer l g f ih => exact fun b F _ u => ih b F true u
  | ask x f ih =>
    intro b F fr u
    have go (h : Never Box.Exposure (Book.answer (RS := RT) x b)) :
        Tree.Cuts Box.Exposure (Box.strings · = true) ((Tree.ask x f).serve Book.answer (fun a _ => pure a) b) fr F :=
      cuts_uncut h (fun r fr' => ih r.1 r.2 F fr' (Law.calls_mono (u.2 r.1) (Nat.sub_le ..))) fr
    rcases x with (⟨key, y⟩ | ⟨g, h, c⟩ | ⟨n, y⟩ | ⟨h, ct, y⟩ | h) | y
    · exact go ((hash_uncut _).bind fun _ => trivial)
    · exact go trivial
    · exact go ((hash_uncut _).bind fun _ => trivial)
    · exact go ⟨fun e => e.elim (fun ⟨_, e⟩ => nomatch e) (fun ⟨_, e⟩ => nomatch e), fun _ => (hash_uncut _).bind fun _ => trivial⟩
    · have rest (seed) (F') (l : F - 1 ≤ F') := cuts_untouched (cut := Box.Exposure) (F := F')
        (f := fun r : _ × Book k => (f r.1).serve Book.answer (fun a _ => pure a) r.2)
        ((senders (RT := RT) h b.made).bind (f := fun c => pure ((seed, (c.getD · [])), { b with down := b.down ++ [h] })) fun _ => trivial)
        fun r => ih r.1 r.2 F' false (Law.calls_mono (u.2 r.1) l)
      simp only [Tree.serve, Book.answer, Quantum.after, Tree.Cuts]
      split_ifs with c
      · exact ⟨u.1, fun seed => rest seed _ le_rfl⟩
      · have e : fr = false := by cases fr; exacts [rfl, (c ⟨.inr ⟨h, rfl⟩, rfl⟩).elim]
        subst e
        have z (i) : @decide (Box.strings (Box.Call.receiver (M := box k) (G := T) h) = true) i = false := @decide_eq_false _ i Bool.false_ne_true
        rw [z]
        exact fun seed => rest seed _ (Nat.sub_le ..)
    · exact go ⟨fun e => e.elim (fun ⟨_, e⟩ => nomatch e) (fun ⟨_, e⟩ => nomatch e), fun _ => trivial⟩

/-! ## From moves to calls of ML-KEM -/
def secFall : SecretCall G → ℕ | .fall .. => 1 | _ => 0
def lowFall : StepCall G ⊕ SecretCall G → ℕ := Sum.elim (fun _ => 0) secFall
def vaultFall : Vault G → ℕ | .fall .. => 1 | _ => 0
theorem none_mapM {ι γ : Type} {w : Q → ℕ} {f : ι → Prog Q R γ} (h : ∀ i, Weighs w (f i) 0) (L : List ι) : Weighs w (L.mapM f) 0 :=
  (Weighs.mapM h L).mono (Nat.mul_zero _).le
theorem arc_none (l : Link G) (o i j : Party G) : Weighs lowFall (l.streamsFor o i j) 0 := by
  unfold Link.streamsFor
  refine Weighs.le (m := 0) (none_mapM (fun u => Weighs.two (n := 0) (m := 0) _ ?_ ?_) _) (fun _ => trivial) le_rfl
  all_goals
    dsimp only
    split_ifs
    exacts [.one le_rfl, .one le_rfl, trivial]
theorem seeds_none (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Weighs lowFall (l.discloseSeeds false L d) 0 :=
  (none_mapM (fun _ => by exact .one le_rfl) L).map _
theorem pads_none (l : Link G) (b) : Weighs lowFall (l.pads b) 0 := by
  refine Weighs.map _ (none_mapM (fun _ => Weighs.two (n := 0) (m := 0) _ ?_ ?_) _) <;> exact .one le_rfl
theorem round_none (l : Link G) (c y) : Weighs lowFall (l.round false c y) 0 := by
  refine Weighs.add (n := 0) (m := 0) (Weighs.one (w := lowFall) (x := Sum.inl (StepCall.sends c y)) le_rfl) fun b => ?_
  split_ifs; exacts [pads_none .., trivial]
theorem repad_none (l : Link G) : Weighs lowFall (l.repad false) 0 := by
  have two (y j) : Weighs lowFall (l.signed y j) 0 := Weighs.two (n := 0) (m := 0) _ (.one le_rfl) (.one le_rfl)
  refine (none_mapM (fun j => Weighs.add (n := 0) (m := 0) (two _ j) fun _ => Weighs.map _ ?_) _).map _
  split_ifs <;> first | exact two _ j | trivial
theorem vault_falls (x : Vault G) : Weighs lowFall (x.answer false) (vaultFall x) := by
  cases x with
  | ora z => exact .one le_rfl
  | count => exact (Weighs.one le_rfl).map _
  | look => exact (Weighs.one le_rfl).map _
  | start j t => exact .one le_rfl
  | sign c ts msg => exact .one le_rfl
  | sec y free => cases y <;> first | exact .one le_rfl | cases free
  | step l r p =>
    show Weighs _ (l.runBelow.elim _ _) _
    rcases l.runBelow with e | e
    · refine Weighs.le (n := 0) (m := 0) (none_mapM (fun j => Weighs.two (n := 0) (m := 0) _ (arc_none ..) (arc_none ..)) _) (fun _ => ?_) le_rfl
      have fin (d : List Pair) (q : Private G) : Weighs lowFall (match l.wide with
          | none => bare (.reply e r q (d.getD · 0) 0) | some x => wideStep false x e r q (d.getD · 0)) 0 := by
        cases l.wide
        exacts [Weighs.one le_rfl, Weighs.le (n := 0) (m := 0) (.one le_rfl) (fun _ => by exact .one le_rfl) le_rfl]
      have u := none_mapM (w := lowFall) (f := fun y : ℕ × ℕ => safely (G := G) (.dither y.1 (l.dither y.2) l.task.roundingRow)) (fun _ => .one le_rfl) l.seeds.zipIdx
      dsimp only
      by_cases c : l.n = 2 ∧ ¬ false = true
      · rw [if_pos c]; exact u.add (m := 0) fun _ => fin ..
      · rw [if_neg c]; exact fin [] _
    · dsimp only [Sum.elim_inr]; split_ifs
      exacts [Weighs.add (n := 0) (m := 0) (round_none ..) fun _ => .one le_rfl, Weighs.one le_rfl]
  | fastSign l c ts msg => exact Weighs.add (n := 0) (m := 0) (round_none ..) fun _ => .one le_rfl
  | peek c r => exact .one le_rfl
  | owed l => exact repad_none l
  | abort l =>
    show Weighs _ (match l.runBelow with | .inl e => _ | _ => _) _
    rcases l.runBelow with e | e
    · refine Weighs.add (n := 0) (m := 0) (.one le_rfl) fun y => ?_
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact Weighs.two (n := 0) (m := 0) _ (seeds_none ..) ((none_mapM (fun _ => by exact .one le_rfl) _).map _)
    · trivial
  | audit l b => exact seeds_none ..
  | fall h P F L R => exact Weighs.add (n := 0) (m := 1) (none_mapM (fun j => (Weighs.one (w := lowFall) (x := .inl (.fall j)) le_rfl).map _) P) fun _ => (Weighs.one le_rfl).map _
theorem aside_calls {c : RingCall G → Bool} {p : Sf G β} {P} (h : Aside p P) : Law.Calls (onBelow c) p 0 := by
  induction p with
  | ret a => trivial
  | draw d f ih => exact fun b _ => ih b (h b)
  | ask x f ih =>
    rcases x with x | z
    exacts [h.elim, ⟨le_rfl, fun r => ih r (h r)⟩]
theorem safe_falls (k : Kit G) (x : SecretCall G) (s : Safe G) : Law.Calls (onBelow ringFall) ((safe k false).host x s) (secFall x) := by
  show Law.Calls _ (s.answer k false x) _
  by_cases d : Deep x
  swap
  · exact Law.calls_mono (aside_calls (aside_answer k s x d)) (Nat.zero_le _)
  cases x with
  | ask f =>
    refine Law.calls_map.2 ?_
    rcases ask_cases s f with ⟨key, w, y, rfl, e⟩ | a
    · rw [e]; exact ⟨le_rfl, fun _ => trivial⟩
    · exact aside_calls a
  | enc h =>
    rcases h with h | key
    · show Law.Calls _ (s.owner.elim _ _) _
      cases s.owner with
      | none => trivial
      | some g =>
        refine ⟨le_rfl, fun r => ?_⟩
        rcases r with _ | x
        exacts [Law.calls_map.2 (aside_calls (aside_next s 32)), Law.calls_map.2 (aside_calls (aside_room s 32))]
    · exact Law.calls_map.2 (aside_calls (aside_next s 32))
  | pair h ct n x y =>
    show Law.Calls _ ((s.kems.getD n (.inr [])).elim _ _ >>= _) _
    rcases s.kems.getD n (.inr []) with a | b
    all_goals exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | outside h ct y => exact ⟨le_rfl, fun _ => trivial⟩
  | fall h set pads => exact ⟨le_rfl, fun r => aside_calls (P := fun _ => True) ((aside_reveal r.2 _ s).bind fun _ _ => by exact trivial)⟩
  | _ => exact d.elim
def secMark : SecretCall G → Bool | .fall .. => true | _ => false
theorem core_falls (last : α → Stand G → X Bool) (y : StepCall G ⊕ SecretCall G) (t) : Law.Calls (onBelow secMark) ((core last).host y t) (lowFall y) := by
  rcases y with y | y
  exacts [calls_side .., ⟨by cases y <;> exact le_rfl, fun _ => trivial⟩]
theorem weighs_mark {Z : Type} {V : Z → Type} {p : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) β} {n : ℕ} {P : β → Prop}
    (h : Law.Spends (onBelow secMark) p n fun a _ => P a) : WSpends (Sum.elim secFall fun _ => 0) p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw d f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | z
    · cases x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
def moveFall : ByteMove G → Bool := (· matches .fall _)
theorem wire_falls (k : Kit G) (ok : k.Ok) (x : ByteMove G) (o : ¬ x.isOra) (s : Wires G) (i : Count.Inv s) :
    WSpends vaultFall (Wires.answer k x s) (moveFall x).toNat fun r _ => Count.Inv r.2 := by
  have e (x : ByteMove G) : WSpends vaultFall (act k x s) 0 fun r _ => Count.Inv r.2 :=
    ((j_act ok.1 x s i).mono (fun _ r => r.1) le_rfl le_rfl le_rfl).weigh vaultFall 0 0 0 (fun v o => by cases v <;> first | exact le_rfl | cases o)
      (fun v _ _ u => by cases v <;> first | exact le_rfl | exact u.elim) (fun v l e _ => by cases v <;> first | exact le_rfl | cases e) le_rfl
  cases x with
  | ora z => exact (o rfl).elim
  | fn f => exact (o rfl).elim
  | fall h => exact fall_spends _ h s i fun _ _ _ => le_rfl
  | _ => simp only [Wires.answer]; exact e _
theorem upper_falls (k : Kit G) (ok : k.Ok) (last : α → Stand G → X Bool) (x : ByteMove G) (o : ¬ x.isOra) (s : (upper k last).σ) (i : Count.Inv s.1.1) :
    Law.Spends (onBelow ringFall) ((upper k last).host x s) (moveFall x).toNat fun r _ => Count.Inv r.2.1.1 := by
  refine Law.spends_map.2 (spends_serve_inner (safe k false) _ _ (safe_falls k) s.2 (P := fun y : x.Reply × (above k last).σ => Count.Inv y.2.1)
    (weighs_mark (Law.spends_map.2 ?_)))
  refine spends_serve_inner ((vault false _ α).comp (core last)) secMark vaultFall (fun y t => Law.calls_map.2 (Law.calls_iff.2 ?_)) s.1.2
    (wspends_via _ (wire_falls k ok x o s.1.1 i))
  exact spends_serve_inner (core last) secMark lowFall (core_falls last) t.2 (P := fun _ => True)
    (wspends_bind.2 ((wspends_via lowFall (vault_falls y)).imp fun _ _ _ => trivial))
theorem upper_last (k : Kit G) (last : α → Stand G → X Bool) (a) (s : (upper k last).σ) : Law.Calls (onBelow ringFall) ((upper k last).last a s) 0 := by
  refine Law.calls_bind.2 (spends_serve_inner (safe k false) _ _ (safe_falls k) s.2 (P := fun _ => True) (weighs_mark (Law.calls_iff.1 ?_)))
  exact calls_right (calls_right (calls_side ..))
theorem spends_spread {U : Upper G α} {p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends (onBelow ringFall) p n P) : Law.Spends (onBelow ringFall) (p.via (spread U)) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw d f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem fallsCut : FallsCut := fun G k α last A F n ok falls pub => by
  refine cuts_box _ _ F false (calls_cut _ _ _ ?_)
  refine calls_serve (c := moveFall) (fun s : (upper k last).σ => Count.Inv s.1.1) (fun x s i => ?_)
    (fun a s => Law.calls_iff.2 (spends_spread (Law.calls_iff.1 (upper_last k last a s)))) _ _ F (fun _ m => nomatch m) (falls _)
  by_cases o : x.isOra
  · cases x with
    | ora z => exact ⟨le_rfl, fun _ => i⟩
    | fn f =>
      cases f with
      | prf key w y => simp only [toRing]; split_ifs <;> exact ⟨le_rfl, fun _ => i⟩
      | _ => exact ⟨le_rfl, fun _ => i⟩
    | _ => cases o
  · have u := spends_spread (upper_falls k ok last x o s i)
    cases x with
    | ora z => exact (o rfl).elim
    | fn f => exact (o rfl).elim
    | _ => simp only [toRing]; exact u
end MoulinHelped.Adaptive.OnBytes.Superposed.Phased
