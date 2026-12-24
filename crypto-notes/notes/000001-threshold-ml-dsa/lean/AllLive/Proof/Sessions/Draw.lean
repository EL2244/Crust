import AllLive.Proof.Sessions.Shared
/-! # Each cell under a token is read once, so it is a draw -/
noncomputable section
namespace AllLive.Proof
open Classical Function Common Common.Hop Couple
open Rime (gaussianSample)
variable {G : Setting}
namespace Draw
/-- The pads and coins under the token of number `n` were not read. -/
def Unread (T : LowTab G) (n : ℕ) : Prop := ∀ lb, (∀ k, T (.under n (.pad lb k)) = none) ∧ T (.under n (.coin lb)) = none
def tie : Tie G (LowTab G) (LowTab G) := fun _ n S T T' => Sync (·.shared) T T' ∧ (∀ j, n ≤ j → ∀ u, T (.under j u) = none) ∧
  ∀ w ∈ S, w.a' = w.a ∧ Unread T w.a.n
variable {c : Outer.Written G} {n : ℕ} {S : Set (Wait G)} {T T₁ T' : LowTab G}
theorem Unread.of {j : ℕ} (u : Unread T j) (e : ∀ x, T₁ (.under j x) = T (.under j x)) : Unread T₁ j :=
  fun lb => ⟨fun k => (e _).trans ((u lb).1 k), (e _).trans (u lb).2⟩
/-- A change at cells under the token of number `j` keeps the tie for the other numbers. -/
theorem tie.other (i : tie c n S T T') {j n' : ℕ} {S' : Set (Wait G)} (e : ∀ y, (∀ x, y ≠ .under j x) → T₁ y = T y) (l : n ≤ n')
    (lt : j < n') (hS : ∀ w ∈ S', w ∈ S ∧ w.a.n ≠ j) : tie c n' S' T₁ T' :=
  ⟨i.1.left fun z p => e z (by rintro x rfl; cases p), fun k hk u => (e _ (by rintro x ⟨⟩; omega)).trans (i.2.1 k (l.trans hk) u),
    fun w hw => ⟨(i.2.2 w (hS w hw).1).1, (i.2.2 w (hS w hw).1).2.of fun x => e _ fun y h => (hS w hw).2 (by cases h; rfl)⟩⟩
theorem keeps (P : LowTab G → Prop) (hP : ∀ T z v, z.shared → P T → P (update T z (some v))) :
    Keeps (.plain (lowHost G)) (lowHost G) call call fun T T' => Sync (·.shared) T T' ∧ P T := fun z T T' hz i =>
  Le.peek (law_read ..) ((law_read ..).trans (by rw [i.1 z hz])) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, i.1.update z v, hP T z v hz i.2⟩
theorem off {z : Low G} (hz : z.shared) (v : z.Ans) (j x) : update T z (some v) (.under j x) = T (.under j x) :=
  update_of_ne (by rintro rfl; cases hz) ..
theorem keeps_tie : Keeps (.plain (lowHost G)) (lowHost G) call call (tie c n S) :=
  keeps _ fun _ _ v hz i => ⟨fun j l u => (off hz v ..).trans (i.1 j l u), fun w hw => ⟨(i.2 w hw).1, (i.2 w hw).2.of (off hz v _)⟩⟩
theorem fits (b : Fixed G) : Fits (.plain (lowHost G)) (lowHost G) (tokened byCell false) early b tie where
  mono _ _ _ _ _ _ _ i l s := ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x c n S T T' i := by
    have := keeps_tie.plain (plain_planted b x) i
    rw [via_self] at this; exact this
  f y c n S T T' i := keeps_tie (.f y) _ _ rfl i
  mask i s lb k v K K' n S T T' lv j := by
    have := keeps_tie.inner false b i s lb k v lv j
    rw [via_self, via_self] at this; exact this
  close gid i c n S T T' j hn _ := Le.draw _ fun fresh => by
    refine Le.bind (J := fun (a : Option (Fin G.r.K → Pair)) T₁ a' u => a' = a ∧ u = T' ∧ ∀ y, (∀ k, y ≠ .under n (.nonce k)) → T₁ y = T y)
      ((Le.freshEach _ (fun k => Low.under n (.nonce k)) (fun _ _ e => by cases e; rfl)
        (fun _ => gaussianSample (32 * G.r.V, 1) (G.r.V, 1)) T fun _ => j.2.1 n le_rfl _).map fun _ _ _ _ j => ⟨by rw [j.1], j.2⟩)
      fun o T₁ o' u ⟨e, e', one⟩ => ?_
    subst e e'
    cases o' with
    | none => exact .pure (.inl ⟨rfl, rfl, j.other (fun y hy => one y fun _ => hy _) n.le_succ n.lt_succ_self fun w hw => ⟨hw, (hn w hw).ne⟩⟩)
    | some y =>
      refine (Le.fresh _ (Low.under n .seed) ((one _ fun _ e => by cases e).trans (j.2.1 n le_rfl _))).bind fun sd T₂ sd' u ⟨e, e', two⟩ => ?_
      subst e e'
      have both (y) (h1 : ∀ k, y ≠ .under n (.nonce k)) (h2 : y ≠ .under n .seed) : T₂ y = T y := (two y h2).trans (one y h1)
      have t₂ := j.other (T₁ := T₂) (fun y hy => both y (fun _ => hy _) (hy _)) n.le_succ n.lt_succ_self fun w hw => ⟨hw, (hn w hw).ne⟩
      have un : Unread T₂ n := fun lb => ⟨fun _ => (both _ (fun _ e => by cases e) fun e => by cases e).trans (j.2.1 n le_rfl _),
        (both _ (fun _ e => by cases e) fun e => by cases e).trans (j.2.1 n le_rfl _)⟩
      have := (keeps (fun T => ((∀ j, n + 1 ≤ j → ∀ u, T (.under j u) = none) ∧ ∀ w ∈ S, w.a' = w.a ∧ Unread T w.a.n) ∧ Unread T n)
        fun _ _ v hz i => ⟨⟨fun j l u => (off hz v ..).trans (i.1.1 j l u), fun w hw => ⟨(i.1.2 w hw).1, (i.1.2 w hw).2.of (off hz v _)⟩⟩,
          i.2.of (off hz v _)⟩).ends b gid i n fresh y sd' ⟨t₂.1, t₂.2, un⟩
      rw [via_self] at this
      refine this.mono fun _ _ _ _ ⟨a, e, e', en, _, k⟩ => .inr ⟨a, a, e, e', en, rfl, rfl, k.1, k.2.1.1, ?_⟩
      rintro w (rfl | hw)
      · exact ⟨rfl, en ▸ k.2.2⟩
      · exact k.2.1.2 w hw
  shown w c n S T T' i _ hw _ := by
    refine .pure ⟨by rw [(i.2.2 w hw).1], rfl, i.1, i.2.1, ?_⟩
    rintro v (rfl | hv)
    · exact i.2.2 w hw
    · exact i.2.2 v hv.1
  test w lb c n S T T' i hn hw _ := by
    refine (Le.freshEach _ (h' := lowHost G) (t' := T') (fun k => Low.under w.a.n (.pad lb k)) (fun _ _ e => by cases e; rfl)
      (fun _ => gaussianSample (2 ^ 31, 1) (1, 1)) T ((i.2.2 w hw).2 lb).1).bind fun g T₁ g' u ⟨e, e', one⟩ => ?_
    subst e e'
    refine (Le.fresh _ (Low.under w.a.n (.coin lb)) ((one _ fun _ e => by cases e).trans ((i.2.2 w hw).2 lb).2)).bind fun x T₂ x' u ⟨e, e', two⟩ => ?_
    subst e e'
    exact .pure ⟨rfl, i.other (fun y hy => (two y (hy _)).trans (one y fun _ => hy _)) le_rfl (hn w hw) fun _ hv => hv⟩
end Draw
theorem draws : Draws := fun _ A _ _ ρ =>
  stored_le Draw.fits (fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h.elim⟩) ρ false A
end AllLive.Proof
