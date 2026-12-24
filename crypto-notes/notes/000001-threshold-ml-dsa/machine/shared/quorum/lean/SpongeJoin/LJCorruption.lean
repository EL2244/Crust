import Adaptive.JCorruption
import SpongeJoin.LJShed
/-! What depends on ML-KEM or on the pad in Adaptive/JCorruption, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Tbl}
  {Ω : Pt → Big} {w w' : World Lang.Store} {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}

theorem playA_ask {α : Type} {c : RCmdA K} {a z' b'} {k : RAnsA K → RCA α} {r}
    (h : Gives Ω ((rctrlA Z.cap E Z.n false z c).via (boxPA codec Z.k Z.r) b) ((a, z'), b')) (hk : Gives Ω (playA Z E (k a) z' b') r) :
    Gives Ω (playA Z E (.ask c k) z b) r := by
  unfold playA at hk ⊢
  rw [Prog.via, via_bind]
  exact h.bind hk
theorem playA_map {α β : Type} {T : RCA α} {a z' b'} (h : Gives Ω (playA Z E T z b) ((a, z'), b')) (f : α → β) :
    Gives Ω (playA Z E (T.map f) z b) ((f a, z'), b') := by
  unfold Prog.map; rw [playA_bind]; exact h.bind rfl

theorem followsF (hB : Blind Rep) (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {p : Id} (f : Corruptible x.W p) :
    ∃ x' h0' z' b', Gives Ω (playA Z E (redF code E pad x p) z b) (((.inr (w.loot p), x'), z'), b') ∧ x'.W = corruption x.W p ∧ x'.s = x.s.shed p ∧
      RelA code Rep E pad Ω (w.shed p) x' h0' z' b' gs fs u v ∧ (x'.W0 = x.W0 ∧ z'.s = z.s ∨
        x'.W0 = corruption x.W0 p ∧ (w.shed p).ek p = none ∧ z'.s = { z.s with eks := E2E.upd z.s.eks (party p) none }) := by
  have un := @h.unread
  obtain ⟨r, k, s, on⟩ := h
  have can := s.can k f
  have p0 := k.sub p f.1
  have pe := party_eq k.fit f.1.1
  have fit := fit_corruption k.fit f.2
  have fit0 := fit_corruption h0 (Nat.lt_of_le_of_lt (k.len _) ((k.com p.1).2 ▸ f.2))
  have met := s.met p p0
  rw [r.shadow.1] at met
  have cr : ∀ (d : Num) (i : Fin 128), ((z.U.add (party p)).com d.val).cor i = decide (i.val ∈ (corruption x.W p d).bad) := fun d i => by
    rw [cor_add can, s.cor, ← Bool.decide_or]; exact decide_eq_decide.2 (by rw [mem_corruption, pe])
  have gn : ∀ q ∈ z.gone, Cor (z.U.add (party p)) q := fun q m => (cor_add can ..).trans (by rw [s.gone q m]; rfl)
  have ng : party p ∉ z.gone := fun m => by have := s.gone _ m; unfold Cor at this; rw [can.2.1] at this; cases this
  have cp : Cor (z.U.add (party p)) (party p) := (cor_add can ..).trans (by simp)
  obtain ⟨w1, w2, -⟩ := shed_rest w p
  have free : ∀ l b', (∀ q, q ≠ p → actsOf l q = actsOf x.acts q) → Grows b b' → Good Ω b' → (w.shed p).ek p = none → (w.shed p).secret p = [] →
      (∀ P ∈ w.procs, P.who ≠ p) → RelA code Rep E pad Ω (w.shed p) ⟨corruption x.W p, corruption x.W0 p, x.s.shed p, l⟩ fit0
        { z with U := z.U.add (party p), s := { z.s with eks := E2E.upd z.s.eks (party p) none } } b' gs fs u v := fun l b' hl g1 g2 e1 e2 b3 => by
    have b2 := (k.again p f.1).bare b3
    refine ⟨((r.grows g1 g2 ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩).shed p0).claim hB fit0 p0 e1 (w1 ▸ b2) (w2 ▸ b3),
      ⟨fit, ?_, fun q a => ?_, fun q a y => ?_, fun q y => ?_, fun q a => ?_,
        fun d => by have := k.len d; simp only [corruption]; split <;> (try rw [List.length_cons]) <;> (try rw [List.length_cons]) <;> omega⟩,
      ⟨add_typ s.typ _, cr, fun d i => ?_, fun q a => ?_, s.rids, gn⟩, on⟩
    · funext d; have := congrFun k.like d; simp only [rebad, corruption] at this ⊢; rw [this]
    · exact honest_corruption.2 ⟨k.sub q (honest_corruption.1 a).1, (honest_corruption.1 a).2⟩
    · exact honest_corruption.2 ⟨k.back q (honest_corruption.1 a).1 ((shed_ne (honest_corruption.1 a).2).1 ▸ y), (honest_corruption.1 a).2⟩
    · rw [w1, w2]
      by_cases n : q = p
      · subst n; exact ⟨e2, b2, b3⟩
      · rw [(shed_ne n).2]; exact k.bare q ((shed_ne n).1 ▸ y)
    · have n := (honest_corruption.1 a).2
      unfold Again
      rw [hl q n, w1, w2, (shed_ne n).2]; exact k.again q (honest_corruption.1 a).1
    · have := s.cor0 d i
      rw [cor_less] at this ⊢
      rw [cor_add can, Bool.and_or_distrib_left, this, ← Bool.decide_and, ← Bool.decide_or]
      exact decide_eq_decide.2 (by rw [mem_corruption, ← pe]; exact or_congr_right ⟨And.right, fun y => ⟨y ▸ ng, y⟩⟩)
    · show _ ↔ (x.s.w.shed p).ek q ≠ none
      rw [(shed_ne (honest_corruption.1 a).2).1]; exact s.met q (honest_corruption.1 a).1
  rw [redF, if_pos f]
  cases e : w.ek p with
  | none =>
    obtain ⟨b1, b2, b3⟩ := k.bare p e
    have e' : (w.shed p).ek p = none ∧ (w.shed p).secret p = [] := (shed_self w p).elim (fun a => ⟨a.1, a.2.1⟩) fun a => by rw [a.1]; exact ⟨e, b1⟩
    refine ⟨_, fit0, _, b, playA_ask (a := .opened none) (by simp only [rctrlA, can, not_true, if_false, if_neg fun m => met.1 m e]; rfl) ?_, rfl, rfl,
      free x.acts b (fun _ _ => rfl) (.refl b) r.good e'.1 e'.2 b3, .inr ⟨rfl, e'.1, rfl⟩⟩
    rw [World.loot, b1, (List.filter_eq_nil_iff (l := w.files)).2 fun y m => by simpa using b2 y m,
      (List.filter_eq_nil_iff (l := w.procs)).2 fun y m => by simpa using b3 y m]; rfl
  | some ek =>
    obtain ⟨m1, -, m3⟩ := r.made p ek p0 e
    obtain ⟨y, y1, y2, y3⟩ := k.again p f.1
    let b₁ : BK := ({ b.1 with hedges := keep b.1.hedges (party p) (Ω (.hedge (party p))).y }, b.2)
    let z₁ : ZA K := { z with U := z.U.add (party p), gone := party p :: z.gone }
    obtain ⟨b', g1, g2, g3⟩ := onto_playA (Z := Z) (z := z₁) (b := b₁) y1 ⟨r.good.ro, r.good.keys⟩
    have gr : Grows b b' := ⟨⟨g2.ext.vals, g2.ext.ro, g2.ext.keys⟩, g2.keys, g2.cnt⟩
    have e3 : y.procs.map (·.store) = (w.procs.filter (·.who = p)).map (·.store) := by
      have := congrArg (List.map (·.2)) y3
      rw [List.map_map, List.map_map] at this; exact this
    have open' : Gives Ω ((rctrlA Z.cap E Z.n false z (.corrupt (party p))).via (boxPA codec Z.k Z.r) b) ((.opened (some
        ((keysOf (Ω (.key (party p)))).1, (keysOf (Ω (.key (party p)))).2, bytesOf (Ω (.hedge (party p))).y)), z₁), b₁) := by
      simp only [rctrlA, can, not_true, if_false, if_pos (met.2 (by rw [e]; nofun)), via, boxPA, keyP, m1]; rfl
    rcases shed_self w p with ⟨e1, e2, c⟩ | ⟨e1, c⟩
    · refine ⟨_, fit0, _, b', playA_ask open' ?_, rfl, rfl, free (x.acts.filter (·.1 ≠ p)) b' (fun _ => actsOf_ne) gr g3 e1 e2
        fun P m n => (c P m).1 (congrArg _ n), .inr ⟨rfl, e1, rfl⟩⟩
      dsimp only
      rw [← m3, playA_bind, World.loot, ← y2, ← e3]
      refine g1.bind ?_
      dsimp only
      rw [if_pos ((unread_shadow r.shadow.2.2.2 p).2 c)]
      refine playA_ask (a := .a .quiet) (b' := b') ?_ rfl
      have nc : ¬ z₁.U.Can (party p) := fun a => by have := a.2.1; rw [show _ = true from cp] at this; cases this
      have fl : (party p :: z.gone).filter (· ≠ party p) = z.gone := by
        rw [List.filter_cons_of_neg (by simp)]; exact List.filter_eq_self.2 fun q m => decide_eq_true fun n => ng (n ▸ m)
      simp only [rctrlA, if_pos nc, ZA.free, if_pos (show party p ∈ z₁.gone ∧ Unread z₁.s (party p).1 from ⟨List.mem_cons_self, un c⟩)]
      simp only [z₁, fl]; rfl
    · have e2 : x.s.shed p = x.s := congrArg (fun a => { x.s with w := a }) (if_neg fun a => c ((unread_shadow r.shadow.2.2.2 p).1 a))
      rw [e1]
      refine ⟨⟨corruption x.W p, x.W0, x.s.shed p, x.acts.filter (·.1 ≠ p)⟩, h0, z₁, b', playA_ask open' ?_, rfl, rfl, ?_, .inl ⟨rfl, rfl⟩⟩
      · dsimp only
        rw [← m3, playA_bind, World.loot, ← y2, ← e3]
        refine g1.bind ?_
        dsimp only
        rw [if_neg fun a => c ((unread_shadow r.shadow.2.2.2 p).1 a)]; rfl
      rw [e2]
      refine ⟨r.grows gr g3 ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩,
        ⟨fit, ?_, fun q a => k.sub q (honest_corruption.1 a).1, fun q a y => honest_corruption.2 ⟨k.back q a y, fun n => by rw [n, e] at y; cases y⟩, k.bare,
          fun q a => by rw [actsOf_ne (honest_corruption.1 a).2]; exact k.again q (honest_corruption.1 a).1,
          fun d => by have := k.len d; simp only [corruption]; split <;> (try rw [List.length_cons]) <;> omega⟩,
        ⟨add_typ s.typ _, cr, fun d i => ?_, s.met, s.rids, fun q m => ?_⟩, on⟩
      · funext d; have := congrFun k.like d; simp only [rebad, corruption] at this ⊢; rw [this]
      · have := s.cor0 d i
        rw [cor_less] at this ⊢
        simp only [z₁]
        rw [cor_add can, ← this]
        by_cases n : (d.val, i) = party p
        · have c2 := can.2.1
          rw [← n] at c2
          simp [n, show (z.U.com d.val).cor i = false from c2]
        · simp [n]
      · rcases List.mem_cons.1 m with rfl | m
        · exact cp
        · exact gn q m
end Threshold.Moulin.Ora
