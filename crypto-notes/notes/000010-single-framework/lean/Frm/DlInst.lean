import Frm.InvDef
import Frm.ArrMain
namespace Frm.Dl
open Skel.Dist Comp Lean.Grind Frm.Lss
variable {Pt K Pb Pp In X Y O Out HX HY Ky Pk Sp : Type}
theorem put_old {α β : Type} {f : Nat → Option α} {g a : Nat} (h : f a = none) (x : α) (φ : α → β) {z} (e : (f g).map φ = some z) :
    (put f a (some x) g).map φ = some z := by
  rw [put_ne _ _ fun k => by rw [k, h] at e; cases e]; exact e

/-- The source with presignatures: the key at the first give, a slot when it is drawn. -/
noncomputable def preBorn (F : Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) :
    Born (Pre.preSrc F mk n).init (Pre.preSrc F mk n).hon (Pre.preSrc F mk n).adv where
  entry (s : Pre.PSt Pt Pp X) g := match g with | 0 => some (F.pub s.k, s.k) | g + 1 => (s.slot g).map fun z => (mk z.1 z.2.1, z.2.2)
  val (s : Pre.PSt Pt Pp X) g := match g with | 0 => some s.k | g + 1 => (s.slot g).map (·.2.2)
  Live (s : Pre.PSt Pt Pp X) g := match g with | 0 => s.given ≠ [] | g + 1 => (s.slot g).isSome
  born a c := match a, c with | .give _, _ => some 0 | .new g _, .part (some _) => some (g + 1) | _, _ => none
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by obtain ⟨k, _, rfl⟩ := supp_map h; cases g <;> simp
  read s i g _ := ⟨_, rfl, fun z e => by
    cases g <;> dsimp only at e <;> split at e
    · exact ⟨e, List.ne_nil_of_mem ‹_›⟩
    · cases e
    · exact ⟨e, by obtain ⟨w, hw, _⟩ := Option.map_eq_some_iff.1 e; exact Option.isSome_iff_exists.2 ⟨w, hw⟩⟩
    · cases e⟩
  keep s a r g z h e := by
    cases a <;> dsimp only [Pre.preSrc] at h
    · rw [supp_pure h]; exact e
    · rw [supp_pure h]; exact e
    · split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h; cases g; exact e; exact put_old (And.right ‹_›) _ _ e
      · rw [supp_pure h]; exact e
    · split at h <;> (rw [supp_pure h]; exact e)
  live s a r g h e := by
    cases a <;> dsimp only [Pre.preSrc] at h
    · rw [supp_pure h] at e; exact .inl e
    · rw [supp_pure h] at e ⊢; cases g; exact .inr rfl; exact .inl e
    · rename_i b W
      split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h
        cases g with
        | zero => exact .inl e
        | succ g =>
          by_cases k : g = b
          · exact .inr (by rw [k])
          · exact .inl (by simpa only [put_ne _ _ k] using e)
      · rw [supp_pure h] at e; exact .inl e
    · split at h <;> (rw [supp_pure h] at e; exact .inl e)
  link s g z e := by cases g; cases e; rfl; obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e; simp only [hw, Option.map_some]
  stay s a r g z h e := by
    cases a <;> dsimp only [Pre.preSrc] at h
    · rw [supp_pure h]; exact e
    · rw [supp_pure h]; exact e
    · split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h; cases g; exact e; exact put_old (And.right ‹_›) _ _ e
      · rw [supp_pure h]; exact e
    · split at h <;> (rw [supp_pure h]; exact e)
  fixed s a r g h e := by
    cases a <;> dsimp only [Pre.preSrc] at h
    · cases e
    · cases e; rfl
    · split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h; cases e; simp only [put_self, Option.map_some, Option.isSome_some]
      · rw [supp_pure h] at e; cases e
    · cases e

theorem cls_step (C : Inv.Cls Ky Pk Sp In X O HX HY) (n : Nat) {s : Inv.SSt Pt Ky Sp X} {a} {r : Inv.SC Pk Sp × Inv.SSt Pt Ky Sp X}
    (h : ((C.src n).adv s a).Supp r) : r.2 = s ∨ (∃ i, a = .give i ∧ r.2 = { s with given := i :: s.given }) ∨
      (∃ g W, s.sets g = none ∧ r.2 = { s with sets := put s.sets g (some W) }) ∨
      ∃ g i, a = .hand g i ∧ r.2 = { s with handed := (g, i) :: s.handed } := by
  rw [supp_pure h]
  cases a <;> dsimp only
  · exact .inl rfl
  · exact .inr (.inl ⟨_, rfl, rfl⟩)
  · split
    · exact .inr (.inr (.inl ⟨_, _, And.right ‹_›, rfl⟩))
    · exact .inl rfl
  · split
    · exact .inr (.inr (.inr ⟨_, _, rfl, rfl⟩))
    · exact .inl rfl
/-- The source of the inversion class: a record is shared at its first give or hand. -/
noncomputable def clsBorn (C : Inv.Cls Ky Pk Sp In X O HX HY) (n : Nat) :
    Born (C.src (Pt := Pt) n).init (C.src (Pt := Pt) n).hon (C.src (Pt := Pt) n).adv where
  entry s g := match g with
    | 0 => some (.key (C.pk s.k), C.kval s.k) | a + 1 => (s.sets a).map fun W => (.slot W (s.xs a).1, (s.xs a).2)
  val s g := match g with | 0 => some (C.kval s.k) | a + 1 => some (s.xs a).2
  Live s g := match g with | 0 => s.given ≠ [] | a + 1 => ∃ i, (a, i) ∈ s.handed
  born a _ := match a with | .give _ => some 0 | .hand g _ => some (g + 1) | _ => none
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by obtain ⟨k, _, h⟩ := supp_bind h; obtain ⟨xs, _, rfl⟩ := supp_map h; cases g <;> simp
  read s i g _ := ⟨_, rfl, fun z e => by
    cases g <;> dsimp only [Inv.ans] at e <;> split at e
    · exact ⟨e, List.ne_nil_of_mem ‹_›⟩
    · cases e
    · exact ⟨e, i, ‹_›⟩
    · cases e⟩
  keep s a r g z h e := by
    rcases cls_step C n h with k | ⟨_, _, k⟩ | ⟨_, _, x, k⟩ | ⟨_, _, _, k⟩ <;> rw [k]
    · exact e
    · exact e
    · cases g; exact e; exact put_old x _ _ e
    · exact e
  live s a r g h e := by
    rcases cls_step C n h with k | ⟨_, rfl, k⟩ | ⟨_, _, x, k⟩ | ⟨_, _, rfl, k⟩ <;> rw [k] at e
    · exact .inl e
    · cases g; exact .inr rfl; exact .inl e
    · exact .inl e
    · cases g with
      | zero => exact .inl e
      | succ g => obtain ⟨j, m⟩ := e; exact (List.mem_cons.1 m).elim (fun k => .inr (by cases k; rfl)) fun k => .inl ⟨j, k⟩
  link s g z e := by cases g; cases e; rfl; obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  stay s a r g z h e := by rcases cls_step C n h with k | ⟨_, _, k⟩ | ⟨_, _, _, k⟩ | ⟨_, _, _, k⟩ <;> rw [k] <;> exact e
  fixed s a r g _ _ := by cases g <;> rfl

section
variable [CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (sh : Nat → Bool) (n : Nat)
theorem sig_step {s : Sig.SSt Pt X} {a} {r : Option Y × Sig.SSt Pt X} (h : ((Sig.src S sh n).adv s a).Supp r) :
    r.2 = s ∨ (∃ i, a = .give i ∧ r.2 = { s with given := i :: s.given }) ∨
      (∃ g W, s.sets g = none ∧ r.2 = { s with sets := put s.sets g (some W) }) ∨
      ∃ g i, a = .hand g i ∧ (s.sets g).isSome ∧ r.2 = { s with hand := (g, i) :: s.hand } := by
  rw [supp_pure h]
  cases a <;> dsimp only
  · exact .inl rfl
  · exact .inr (.inl ⟨_, rfl, rfl⟩)
  · split
    · exact .inr (.inr (.inl ⟨_, _, And.right ‹_›, rfl⟩))
    · exact .inl rfl
  · split
    · rename_i x; obtain ⟨W, x, _⟩ := x; exact .inr (.inr (.inr ⟨_, _, rfl, by rw [x]; rfl, rfl⟩))
    · exact .inl rfl
/-- The source of the Fiat-Shamir class with a seed. -/
noncomputable def sigBorn : Born (Sig.src (Pt := Pt) S sh n).init (Sig.src (Pt := Pt) S sh n).hon (Sig.src (Pt := Pt) S sh n).adv where
  entry (s : Sig.SSt Pt X) g := match g with
    | 0 => some (.key (S.φ s.x), s.x)
    | g + 1 => (s.sets g).map fun W => (.slot W (Sig.shown S sh s.ks g), s.ks.getD g 0)
  val (s : Sig.SSt Pt X) g := match g with | 0 => some s.x | g + 1 => some (s.ks.getD g 0)
  Live (s : Sig.SSt Pt X) g := match g with | 0 => s.given ≠ [] | g + 1 => ∃ i, (g, i) ∈ s.hand
  born a _ := match a with | .give _ => some 0 | .hand g _ => some (g + 1) | _ => none
  Ok (s : Sig.SSt Pt X) := ∀ g i, (g, i) ∈ s.hand → (s.sets g).isSome
  ok0 s h := by obtain ⟨k, _, h⟩ := supp_bind h; obtain ⟨xs, _, rfl⟩ := supp_map h; exact nofun
  okS s a r h o := by
    rcases sig_step S sh n h with k | ⟨_, _, k⟩ | ⟨b, W, x, k⟩ | ⟨_, _, _, x, k⟩ <;> rw [k]
    · exact o
    · exact o
    · intro g i m
      have := o g i m
      have ne : g ≠ b := fun e => by rw [e, x] at this; cases this
      show (put s.sets b (some W) g).isSome
      rw [put_ne _ _ ne]; exact this
    · intro g i m; exact (List.mem_cons.1 m).elim (fun e => by cases e; exact x) (o g i)
  start s g h := by obtain ⟨k, _, h⟩ := supp_bind h; obtain ⟨xs, _, rfl⟩ := supp_map h; cases g <;> simp
  read s i g o := ⟨_, rfl, fun z e => by
    cases g <;> dsimp only at e <;> split at e
    · exact ⟨e, List.ne_nil_of_mem ‹_›⟩
    · cases e
    · rename_i g m
      obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (o g i m)
      exact ⟨by rw [hW] at e; simp only [hW, Option.map_some]; exact e, i, m⟩
    · cases e⟩
  keep s a r g z h e := by
    rcases sig_step S sh n h with k | ⟨_, _, k⟩ | ⟨_, _, x, k⟩ | ⟨_, _, _, _, k⟩ <;> rw [k]
    · exact e
    · exact e
    · cases g; exact e; exact put_old x _ _ e
    · exact e
  live s a r g h e := by
    rcases sig_step S sh n h with k | ⟨_, rfl, k⟩ | ⟨_, _, x, k⟩ | ⟨_, _, rfl, _, k⟩ <;> rw [k] at e
    · exact .inl e
    · cases g; exact .inr rfl; exact .inl e
    · exact .inl e
    · cases g with
      | zero => exact .inl e
      | succ g => obtain ⟨j, m⟩ := e; exact (List.mem_cons.1 m).elim (fun k => .inr (by cases k; rfl)) fun k => .inl ⟨j, k⟩
  link s g z e := by cases g; cases e; rfl; obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  stay s a r g z h e := by rcases sig_step S sh n h with k | ⟨_, _, k⟩ | ⟨_, _, _, k⟩ | ⟨_, _, _, _, k⟩ <;> rw [k] <;> exact e
  fixed s a r g _ _ := by cases g <;> rfl
end

section
variable [CommRing K] [Mod K X] [Mod K O] {a : Arr.Arr} (w : Arr.World a) (E : Arr.Env a K X O) {A C : Type}
/-- **Each source with records that are created by calls of the adversary (Born) has a Shamir dealer** that meets the premise of the configuration theorem. -/
theorem dealt (hf : a.f ≤ a.deg) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (Y : Src (Fin a.N) Pb X A C) (Z : Born Y.init Y.hon Y.adv) :
    Realizes 0 (dealerG (Arr.sh a w E) (Arr.cor a w) (coins K (unif u) a.deg) Z) (simG _ (Arr.cor a w) (coins K (unif u) a.deg) Z.born)
      ((deal (Arr.sh a w E) (Arr.cor a w) 0).on Y) :=
  dealerG_realizes Y Z (fun _ => rfl) (Arr.hides a w E hf) (fair_unif (Arr.sh a w E) hn hm)
end
end Frm.Dl
