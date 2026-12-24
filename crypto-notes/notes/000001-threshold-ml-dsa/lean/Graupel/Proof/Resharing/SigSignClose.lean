import Graupel.Proof.Resharing.SigSignBase
import Graupel.Proof.Top.MirSignClose
open Common Common.Hop Graupel.Proof
/-! # Graupel across resharing: step W3 keeps the relation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes task_of_seat Low Floor
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α β γ : Type} {w w' : Under E T N C} {l : Seen E}
namespace Ground
variable {G : Ground F T N C} {p : Secrets}
theorem Sim.mapLeft {a : Code E α} {b : Mixed (E := E) T N C β} {f : α → γ} {P : γ → Seen E → β → Under E T N C → Prop}
    (h : G.Sim p a b l w fun x => P (f x)) : G.Sim p (f <$> a) b l w P := fun X Y d e => by
  rw [val_map]; exact h _ Y (fun x => d (f x)) fun x => e (f x)
/-- The left side hashes n inputs in turn, and lists them. -/
theorem Sim.hashEach {b : Mixed (E := E) T N C β} {P : α → Seen E → β → Under E T N C → Prop} {n : ℕ}
    (x : Fin n → HashInput E) : ∀ {k : (Fin n → Digest) → Code E α} {l : Seen E},
    (∀ l', l ⊆ l' → (∀ j, x j ∈ l') → G.Sim p (k fun j => F.hash (x j)) b l' w P) →
      G.Sim p (_root_.Common.each n (fun j => Graupel.hash (x j)) >>= k) b l w P := by
  induction n with
  | zero =>
    intro k l h
    have := h l (List.Subset.refl _) (·.elim0)
    rw [show (fun j => F.hash (x j)) = Fin.elim0 from funext (·.elim0)] at this
    exact this
  | succ n ih =>
    intro k l h
    rw [_root_.Common.each, LawfulMonad.bind_assoc]
    refine .hash fun _ => ?_
    rw [LawfulMonad.bind_assoc]
    refine ih (fun j => x j.succ) fun l' sub mem => ?_
    have := h l' (List.Subset.trans (List.subset_cons_self ..) sub) (Fin.cases (sub List.mem_cons_self) mem)
    rw [show (fun j => F.hash (x j)) = Fin.cons (F.hash (x 0)) fun j => F.hash (x j.succ) from
      (Fin.cons_self_tail fun j => F.hash (x j)).symm] at this
    exact this
theorem lockValues_eq (i : Party) (t : Task) (B : Fin 5 → LockMatrix) (ct : Fin 5 → Ciphertext) (π : LockPlace)
    (h : π.val < lockPlaces #t.signers) : lockValues (G.secrets i) t.signers B ct π =
    (setup E T N C).ofLock (G.task t).set (G.store.share (G.task t)) B ct i ⟨π, h⟩ := by
  unfold Two.Up.Setup.ofLock
  rw [Fin.ofNat_val_eq_self]; rfl

set_option maxRecDepth 20000 in
/-- One attempt of step W3. -/
theorem close_round {i : Party} {t : Task} {n : ℕ} {a : Attempt} {k : Kept E} {o : Pick} {W x ls l'} {A : Attempt → Prop}
    (hi : G.Hides i) (wave : G.Waved l i t (W.rid (links F T N C)) W) (seeds : lift F (W.seedsIn (links F T N C) x) ∈ l)
    (told : lift F (W.toldIn (links F T N C) x ls) ∈ l) (hl : ls a = some l') (ok : A a)
    (try' : w.mem.tries n a = .told (G.attempt i t n a k.block) W x o) (dith : G.Dithered w i t n a k true) :
    G.Sim (G.secrets i) (shareResponse (G.secrets i) t.signers (W.rid (links F T N C))
      ((links F T N C).hash (W.toldIn (links F T N C) x ls)) a ((k, o), l')) (wide (.close n a ls)) l w fun y l₁ y' u =>
      G.Within w n (fun j => j = a ∧ A a) l₁ u ∧
        some y = y'.map fun v => (fun π => if π.val < lockPlaces #t.signers then v.1 π else 0, v.2) := by
  obtain ⟨ctilde, c⟩ := o
  obtain ⟨⟨d₀, old, hy⟩, free⟩ := dith
  obtain ⟨B, reply, tries, mu⟩ := W
  obtain ⟨L, coin, hB⟩ := wave.2.1.1
  obtain rfl : B = G.batch t L coin := hB
  set W : Wide.Content (setup E T N C) := ⟨G.batch t L coin, reply, tries, mu⟩ with hW
  let at' := G.attempt i t n a k.block
  let y := at'.onLock G.low.T W x (ctilde, c) ls l'
  let y' := at'.onZ G.low.T W x (ctilde, c) ls
  rw [shareResponse_eq]
  refine .hash fun _ => .hashEach _ fun l₀ sub₀ halves => .hash fun _ => .hash fun _ => .left (x := Up.multOf G.low.top (W.rid (links F T N C), a) ctilde l')
    (fun _ _ => .each fun j => gives_oracle (.lockMatrix _ a ctilde (lockTag j l')) _ _) fun X Y _ e => ?_
  rw [val_wide, Low.val_close (a := at') try' hl old fun u h1 h2 => free u h1 fun _ => h2, val_coins hi.own]
  refine avg_le_avg fun uk _ => ?_
  rw [val_coins hi.own]
  refine le_of_le_of_eq (avg_le_avg fun u _ => ?_) (avg_lock n a t.signers (places_le _) _ ..)
  rw [val_coins hi.own]
  refine le_of_le_of_eq (avg_le_avg fun u' _ => ?_) (avg_response n a _ ..)
  have p1 := gives_pad (l := .ciphertext (G.table.ctResponse c) :: lockInput F i G.table a k.block c l' :: l₀)
    hi wave.1 .lock ⟨(links F T N C).hash (W.toldIn (links F T N C) x ls), a,
      F.hash (lockInput F i G.table a k.block c l')⟩ y rfl rfl
  have p2 := gives_pad (l := .ciphertext (G.table.ctResponse c) :: lockInput F i G.table a k.block c l' :: l₀)
    hi wave.1 .response ⟨(links F T N C).hash (W.toldIn (links F T N C) x ls), a,
      F.hash (.ciphertext (G.table.ctResponse c))⟩ y' rfl rfl
  refine (gives_oracle _ _ _ _).trans_le ?_
  refine (p1 _ _ _).trans_le ?_
  refine (p2 _ _ _).trans_le ?_
  refine (val_pure ..).trans_le ?_
  refine e _ _ _ _ ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · refine Mirror.Near.mono (A := (· = a)) (Near.quiet rfl (fun m b v h => ?_) rfl) fun _ z => ⟨z, ok⟩
    exact (setAt_other _ _ h).trans ((setAt_other _ _ h).trans (setAt_other _ _ h))
  · have sub₁ : l₀ ⊆ .ciphertext (G.table.ctResponse c) :: lockInput F i G.table a k.block c l' :: l₀ :=
      List.Subset.trans (List.subset_cons_self ..) (List.subset_cons_self ..)
    have sub := List.Subset.trans (List.Subset.trans (List.subset_cons_self ..) sub₀) sub₁
    intro z m
    rcases List.mem_cons.1 m with rfl | m
    · refine .inr ((wave.mono sub).fit rfl fun v m => ?_)
      simp only [Wide.Input.hashed, Wide.At.onLock, Wide.Content.chain, Wide.Input.batch, List.mem_cons, List.mem_append,
        List.mem_map, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, -, rfl⟩
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)),
        .inr (.inr (.inr (.inr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))),
        .inr (.inr (.inr (.inr (.inr (sub₁ (sub₀ (List.mem_cons_self ..))))))),
        .inr (.inr (.inr (.inr (.inr (sub told))))), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr (.inl rfl)))),
        .inr (.inr (.inr (.inr (.inr (sub seeds))))), .inr (.inr (.inr (.inr (.inr (sub₁ (halves j))))))]
    rcases List.mem_cons.1 m with rfl | m
    · refine .inr ((wave.mono sub).fit rfl fun v m => ?_)
      simp only [Wide.Input.hashed, Wide.At.onZ, Wide.Content.chain, Wide.Input.batch, List.mem_cons, List.not_mem_nil,
        or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr (.inr (.inr (List.mem_cons_self ..))))),
        .inr (.inr (.inr (.inr (.inr (sub told))))), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr (.inl rfl)))),
        .inr (.inr (.inr (.inr (.inr (sub seeds)))))]
    · exact .inl m
  · refine congrArg some (Prod.ext (funext fun π => ?_) (funext fun j => ?_))
    · refine ite_congr rfl (fun h => ?_) fun _ => rfl
      refine (add_assoc _ _ _).symm.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) rfl)
      refine Eq.trans ?_ (dif_pos h).symm
      exact congrArg (fun z => ((smudge E .lock (2 ^ 11) z (u π) : ℤ) : ZMod (2 ^ 11))) (lockValues_eq i t _ _ π h)
    · refine (add_assoc _ _ _).symm.trans
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) rfl) rfl)
      rw [hy]; rfl

theorem told_keeps (G : Ground F T N C) {s : State E} {r : ℕ} {t rid view live} (h : s.run r = .told t rid view live) (v) :
    G.Keeps s r (.values v) := by
  intro i g l w _ hi all mem _
  have h' : s.bare.run r = .told t rid view fun a => (live a).map fun v => (v.1.shown, v.2) := congrArg Run.bare h
  rw [step_told h, thin_told g h']
  simp only [bare_alive, Option.isSome_map]
  split_ifs with al full
  · have tie := mem.runs r
    rw [h] at tie
    rcases tie with z | ⟨-, W, o, wave, rfl, seeds, tries⟩
    · obtain ⟨_, _, _, _, e⟩ := al; cases e.symm.trans z
    obtain rfl := wave.2.1.2.1
    rw [mem.secrets]
    refine .hash fun _ => .map (Sim.tries (g.batch (W.rid (links F T N C))) ((s.run r).Holds (W.rid (links F T N C)))
      (fun _ x (y : Option Up.Closed) _ => x = y.map fun v => (fun π => if π.val < lockPlaces #t.signers then v.1 π else 0, v.2))
      (fun _ _ _ _ _ _ q => q) fun a l' u sub near => ?_) fun x l' y u ⟨sub, within, done⟩ => ?_
    · beta_reduce
      cases e : live a with
      | none => exact .pure ⟨.refl, rfl⟩
      | some k =>
        obtain ⟨l₀, e'⟩ := Option.isSome_iff_exists.1 ((full a).2 (by beta_reduce; rw [e]; rfl))
        have sub' : l ⊆ l' := List.Subset.trans (List.subset_cons_self ..) sub
        have same := (near.same a (not_not.2 rfl)).1
        rw [e']
        exact .mapLeft (close_round (k := k.1) (o := k.2) hi (wave.mono sub') (sub' seeds) (sub (List.mem_cons_self ..)) e'
          (by rw [h]; exact ⟨rfl, by rw [e]; rfl⟩) (same.1.trans (tries a k e).1) ((tries a k e).2.keep same))
    · obtain rfl : x = _ := funext done
      exact .turn all mem al within (List.Subset.trans (List.subset_cons_self ..) sub) id (fun _ _ c => c.elim) trivial
  · exact .pure (.drop' (A := fun _ => False) all mem al.live .refl (List.Subset.refl _))
  · exact .pure (.refuse all mem)
end Ground
end Graupel.Reshare.Mirror
