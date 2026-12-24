import Rime.Estimates.Repair.Proof.CoverTop
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCorr
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t t' : Right T}
theorem ext_trans (h : Ext S S') (h' : Ext S' F) : Ext S F where
  log := List.Subset.trans h.log h'.log
  params p hp := h'.params p (h.params p hp)
  away := List.Subset.trans h.away h'.away
  forged a := h'.forged (h.forged a)
  past m q hq := by
    obtain ⟨q', a, b, c, d, e, f, k⟩ := h.past m q hq
    obtain ⟨q'', a', b', c', d', e', f', k'⟩ := h'.past m q' a
    exact ⟨q'', a', b'.trans b, c'.trans c, d'.trans d, e'.trans e, f.trans f', fun n =>
      ⟨((k' (k n).2).1).trans (k n).1, (k' (k n).2).2⟩⟩
theorem later_mono {P} (h : Later g r S P) (e : Ext S S') : Later g r S' P :=
  fun F ms gid a => h F ms gid (ext_trans e a)
theorem dead_mono (h : Dead g r S) (e : Ext S S') : Dead g r S' := fun F a => h F (ext_trans e a)
theorem foreign_mono {z : Root G} (h : Foreign g S z) (e : Ext S S') : Foreign g S' z :=
  ⟨fun y a b => e.log (h.1 y a b), fun p a => e.away (h.2 p a)⟩
theorem honest_ld (f : Fit T C' ld w) : Honest ld := fun a => by
  have := List.find?_some f.lead; simp at this; exact this (f.sub a)
theorem cover_sub (f : Fit T C' ld w) {C : PieceSet G} (hC : C ∈ cover C') : G.W.C ⊆ C.1 := (covered G C' f.wide f.sub).1.2.1 C hC
theorem cover_self (f : Fit T C' ld w) : C' ∈ cover C' := (covered G C' f.wide f.sub).1.1
theorem lead_honest (f : Fit T C' ld w) {C : PieceSet G} {j : Party G} (hC : C ∈ cover C') (hj : dealer C = some j) : Honest j := fun a => by
  have := List.find?_some hj; simp at this; exact this (cover_sub f hC a)
def core (b : Box' T) := (b.star, b.toss, b.seen, b.sent, b.seeds, b.piece, b.image, b.taken, b.si, b.listed, b.img, b.closed, b.shares)
theorem seedOf_frame {R R' : Run G} {b b' : Box' T} (c : core b' = core b)
    (hr : ∀ C ∈ cover C', ∀ j, dealer C = some j → rsOf S'.1 (R'.ms j) = rsOf S.1 (R.ms j)) (a : Party G) (C : PieceSet G) :
    seedOf g C' S' R' b' a C = seedOf g C' S R b a C := by
  simp only [core, Prod.mk.injEq] at c
  unfold seedOf seedAt; rw [c.2.2.2.2.1]
  split_ifs with h1 h2
  · rfl
  · cases e : dealer C with
    | none => rfl
    | some j => rw [Option.map_some, Option.map_some, hr C h2 j e]
  · rfl
theorem shared_frame {R R' : Run G} {sid a h} {b b' : Box' T} (s : Shared g C' S R b sid a h) (c : core b' = core b)
    (hr : ∀ C ∈ cover C', ∀ j, dealer C = some j → rsOf S'.1 (R'.ms j) = rsOf S.1 (R.ms j)) : Shared g C' S' R' b' sid a h := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  refine ⟨s1, s2, ?_, fun C => (s4 C).trans (seedOf_frame c hr a C).symm, s5⟩
  simp only [core, Prod.mk.injEq] at c
  rw [c.2.2.2.2.2.2.2.2.2.2.2.2]; exact s3
theorem star_frame {R : Run G} {u u' : Up T} {b b' : Box' T} {pid V} (h : Star g C' ld r S R u b pid V) (f : Fit T C' ld w) (e : Ext S S')
    (hp : ∀ j, Honest j → S'.1.2.past[R.ms j]? = S.1.2.past[R.ms j]? ∧ alive S'.1 (R.ms j) = alive S.1 (R.ms j) ∧
      b'.kem (R.ms j) = b.kem (R.ms j)) (hu : u'.mine = u.mine) (c : core b' = core b) (n : Bool)
    (hn : if n then ∃ gid V P, (∀ j, Honest j → ∃ x, R.sealed j = some (gid, V, P, x)) ∧
      b'.group = some ⟨⟨gid, P.rho, g (.inl (.a P.rho)), P.img, fun _ => none⟩, P.sid⟩ ∧ b'.log = under S'.1.1.log gid
      else b'.group = none ∧ b'.log = [] ∧ b'.links = fun _ => T.empty) (hh : Honest G.W.h) :
    Star g C' ld r S' { R with named := n } u' b' pid V := by
  have hl := honest_ld f
  have c₀ := c
  simp only [core, Prod.mk.injEq] at c
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := c
  have nt (j) (a : Honest j) (k) : nth S'.1 (R.ms j) k = nth S.1 (R.ms j) k := by simp only [nth, steps, (hp j a).1]
  have rs (j) (a : Honest j) : rsOf S'.1 (R.ms j) = rsOf S.1 (R.ms j) := by simp only [rsOf, (hp j a).1]
  have sg (j) (a : Honest j) : sigmaOf S'.1 (R.ms j) = sigmaOf S.1 (R.ms j) := by simp only [sigmaOf, (hp j a).1]
  have sh {sid a x} (s : Shared g C' S R b sid a x) : Shared g C' S' { R with named := n } b' sid a x :=
    shared_frame s c₀ fun C hC j hj => rs j (lead_honest f hC hj)
  have sa : seedAt b' = seedAt b := by funext C; simp only [seedAt, c5]
  refine ⟨c1 ▸ h.star, hu ▸ h.mine, later_mono h.later e, fun j a => (hp j a).1 ▸ h.seat j a, h.view, ?_,
    fun j a => (hp j a).2.1 ▸ h.alive j a, fun j y x z d a n => (hp j a).2.2 ▸ h.one j y x z d a (nt j a 0 ▸ n),
    fun j a n => h.one' j a (nt j a 0 ▸ n), c3 ▸ h.seen, fun x hx => ?_, fun a y x z ps tr d ha n => h.two a y x z ps tr d ha (nt a ha 1 ▸ n), fun n => ?_,
    c4 ▸ h.self, c8 ▸ h.taken,
    fun a y x z v d ha n => ?_, fun n => c9 ▸ h.three' (nt ld hl 2 ▸ n), fun a y x V P z gid ha n => ?_, fun a ha n => ?_,
    fun a ha hs C => by rw [sa, c5]; exact h.kept a ha hs C, c5 ▸ h.seeds, fun a gid V P x s => ?_, ?_, c12 ▸ h.closed, c11 ▸ h.img, hn, later_mono h.began e, h.tossed⟩
  · obtain ⟨cs, a, b⟩ := h.toss
    exact ⟨cs, by rw [c2, rs _ hh]; exact a, fun j x y => by rw [rs j x]; exact b j x y⟩
  · obtain ⟨V₂, a1, a2⟩ := h.made x hx
    refine ⟨V₂, a1, fun a ha => ?_⟩
    rw [rs a ha, sg a ha, c4, c6, c7]; exact a2 a ha
  · rw [c4, c6, c7]; exact h.two' n
  · rw [c9, c10]; exact h.three a y x z v d ha (nt a ha 2 ▸ n)
  · obtain ⟨a1, a2, a3, a4, a5, x, y, a6, a7, a8⟩ := h.four a y x V P z gid ha (nt a ha 3 ▸ n)
    exact ⟨a1, c11 ▸ a2, a3, c12 ▸ a4, c3 ▸ a5, x, y, a6, a7, sh a8⟩
  · rw [c13, c12]; exact h.four' a ha (nt a ha 3 ▸ n)
  · rw [nt a (by_contra fun k => by simp [h.first.2.2.2 a k] at s)]; exact h.sealed a gid V P x s
  · obtain ⟨a1, a2, a3, a4⟩ := h.first
    have k (n) : (∃ a, Honest a ∧ (nth S.1 (R.ms a) n).isSome) → ∃ a, Honest a ∧ (nth S'.1 (R.ms a) n).isSome :=
      fun ⟨a, x, y⟩ => ⟨a, x, nt a x n ▸ y⟩
    exact ⟨fun e x => k _ (a1 e x), fun e x => k _ (a2 e x), fun e x => k _ (a3 e x), a4⟩
def rim (b : Box' T) := (b.lost, b.won, b.mine, b.pid, b.made, b.kem, b.past, b.watched)
theorem corr_frame (h : Corr g C' ld r S t) (f : Fit T C' ld w) (e : Ext S S') (past : S'.1.2.past = S.1.2.past)
    (insts : S'.1.1.runs = S.1.1.runs) (fresh : S'.1.2.forged = none) (params : S'.1.1.description = S.1.1.description)
    (up : (t'.1.vk, t'.1.params, t'.1.away, t'.1.log, t'.1.insts, t'.1.firsts, t'.1.mine) =
      (S'.1.1.vk, S'.1.1.description, S'.1.1.away, S'.1.1.log, t.1.insts, t.1.firsts, t.1.mine))
    (c : core t'.2 = core t.2) (c' : rim t'.2 = rim t.2) (n : Bool) (run : t'.1.run = t.1.run.map fun R => { R with named := n })
    (roots : ∀ V ∈ t'.2.roots, V ∈ t.2.roots ∨ ∃ z, Foreign g S' z ∧ Hop.eval (reads g G.W.h) z.value.run = some V)
    (macs : ∀ c ∈ t'.2.macs, c ∈ t.2.macs ∨ Later g r S' fun _ _ gid => c.2 ≠ gid)
    (pads : ∀ c ∈ t'.2.pads, c ∈ t.2.pads ∨ Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2)
    (signers : S'.1.1.signers.length = t'.1.signers.length ∧
      ∀ n x y, S'.1.1.signers[n]? = some x → t'.1.signers[n]? = some y → Signs g C' r S' t' n x y)
    (links : ∀ n l, S'.1.1.signers.length ≤ n → S'.1.1.links (n, l) = T.empty ∧ t'.1.links (n, l) = T.empty ∧
      ∀ i, t'.2.links (i, n, l) = T.empty) (logs : ∀ x ∈ S'.1.1.log, ∃ y ∈ S'.1.1.signers, y.1.gid = x.1)
    (named : ∀ R ∈ t.1.run, if n then ∃ gid V P, (∀ j, Honest j → ∃ x, R.sealed j = some (gid, V, P, x)) ∧
      t'.2.group = some ⟨⟨gid, P.rho, g (.inl (.a P.rho)), P.img, fun _ => none⟩, P.sid⟩ ∧ t'.2.log = under S'.1.1.log gid
      else t'.2.group = none ∧ t'.2.log = [] ∧ t'.2.links = fun _ => T.empty)
    (plain : t.1.run = none → t'.2.group = none ∧ t'.2.log = [] ∧ t'.2.links = fun _ => T.empty) : Corr g C' ld r S' t' := by
  have c₀ := c
  simp only [rim, core, Prod.mk.injEq] at c c' up
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := c
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := c'
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := up
  have al : alive S'.1 = alive S.1 := by funext m; simp only [alive, insts]
  have nt : nth S'.1 = nth S.1 := by funext m k; simp only [nth, steps, past]
  have onr : OnRun t'.1 = OnRun t.1 := by funext m; unfold OnRun; rw [run]; cases t.1.run <;> simp
  refine ⟨d1 ▸ h.lost, d2 ▸ h.won, u1, u2, u3, u4, fresh, ?_, u5 ▸ insts ▸ h.length, ?_, u6 ▸ past ▸ h.firsts, ?_, ?_, ?_, ?_,
    d8 ▸ past ▸ h.watched, fun V a => (roots V a).elim (fun a => (h.roots V a).imp fun z y => ⟨foreign_mono y.1 e, y.2⟩) id,
    d6 ▸ al ▸ h.kem, fun m hm => by rw [onr, al]; exact h.past m (d7 ▸ hm), fun x a => (macs x a).elim (fun a => later_mono (h.macs x a) e) id,
    fun x a => (pads x a).elim (fun a => later_mono (h.pads x a) e) id, signers, links, logs, fun R a => ?_, fun a => ?_, ?_⟩
  · unfold Twice; rw [past]; exact h.once
  · rw [u5, insts, onr, run]; intro m i a x; rw [h.insts m i a x]; cases t.1.run <;> rfl
  · rw [u7, d3]; unfold mineOf; rw [past]; exact h.mine
  · rw [d4, past, params]; exact h.pid
  · rw [d4, d5, past]; exact h.made
  · rw [d5, d6, d7, past]; exact h.unmade
  · rw [run] at a; obtain ⟨R₀, a', rfl⟩ := Option.mem_map.1 a
    obtain ⟨pid, V, x, y⟩ := h.run R₀ a'
    exact ⟨pid, V, d4 ▸ x, star_frame y f e (fun j _ => ⟨by rw [past], by rw [al], by rw [d6]⟩) u7 c₀ n (named R₀ a') f.honest⟩
  · have a' : t.1.run = none := by rw [run] at a; simpa using a
    obtain ⟨p, q⟩ := h.plain a'; obtain ⟨x, y, z⟩ := plain a'
    refine ⟨⟨c1 ▸ p.star, c3 ▸ p.seen, c4 ▸ p.sent, c8 ▸ p.taken, c5 ▸ p.seeds, c6 ▸ p.piece, c7 ▸ p.image, c9 ▸ p.si,
      c11 ▸ p.img, c13 ▸ p.shares, c12 ▸ p.closed, x, y, z⟩, ?_⟩
    rw [u7, nt, al, c2, u6, d8]; exact q
  · rw [u7, c2, run]; intro a; obtain ⟨x, y⟩ := h.toss a; exact ⟨x, by rw [y]; rfl⟩
theorem signs_frame {n x y} (h : Signs g C' r S t n x y) (e : Ext S S') (past : S'.1.2.past = S.1.2.past) (c : core t'.2 = core t.2)
    (run : ∀ R ∈ t.1.run, R.named → ∃ R' ∈ t'.1.run, R'.named ∧ R'.ms = R.ms ∧ R'.kept = R.kept) (gr : ∀ x ∈ t.2.group, t'.2.group = some x)
    (l : ∀ l, S'.1.1.links (n, l) = S.1.1.links (n, l) ∧ t'.1.links (n, l) = t.1.links (n, l) ∧
      ∀ i, t'.2.links (i, n, l) = t.2.links (i, n, l)) : Signs g C' r S' t' n x y := by
  rcases y with y | ⟨gid, i⟩
  · exact ⟨h.1, fun k => by rw [(l k).1, (l k).2.1]; exact h.2.1 k, later_mono h.2.2 e⟩
  · obtain ⟨a, b, c', d, ⟨R, x, y, z, k⟩, f⟩ := h
    obtain ⟨R', x', y', z', k'⟩ := run R x y
    exact ⟨gr _ a, b, c', d, ⟨R', x', y', shared_frame z c fun _ _ _ _ => by simp only [rsOf, past, z'], k' ▸ k⟩,
      fun k => by rw [(l k).1, (l k).2.2]; exact f k⟩
theorem corr_quiet (h : Corr g C' ld r S t) (f : Fit T C' ld w) (e : Ext S S') (past : S'.1.2.past = S.1.2.past)
    (same : (S'.1.1.runs, S'.1.1.description, S'.1.1.signers, S'.1.1.links, S'.1.1.log) =
      (S.1.1.runs, S.1.1.description, S.1.1.signers, S.1.1.links, S.1.1.log)) (fresh : S'.1.2.forged = none)
    (up : t'.1 = { t.1 with away := S'.1.1.away }) (vk : S'.1.1.vk = S.1.1.vk)
    (c : core t'.2 = core t.2) (c' : rim t'.2 = rim t.2) (c'' : (t'.2.group, t'.2.log, t'.2.links) = (t.2.group, t.2.log, t.2.links))
    (roots : ∀ V ∈ t'.2.roots, V ∈ t.2.roots ∨ ∃ z, Foreign g S' z ∧ Hop.eval (reads g G.W.h) z.value.run = some V)
    (macs : ∀ c ∈ t'.2.macs, c ∈ t.2.macs ∨ Later g r S' fun _ _ gid => c.2 ≠ gid)
    (pads : ∀ c ∈ t'.2.pads, c ∈ t.2.pads ∨ Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2) :
    Corr g C' ld r S' t' := by
  simp only [Prod.mk.injEq] at same c''
  obtain ⟨s1, s2, s3, s4, s5⟩ := same; obtain ⟨g1, g2, g3⟩ := c''
  refine corr_frame h f e past s1 fresh s2 (by rw [up, vk, s2, s5, ← h.vk, ← h.params, ← h.log]) c c'
    ((t.1.run.map (·.named)).getD false) (by rw [up]; cases t.1.run <;> rfl) roots macs pads ?_ ?_ (by rw [s3, s5]; exact h.logs) ?_ ?_
  · rw [s3]
    exact ⟨by rw [up]; exact h.signers.1, fun n x y a b => signs_frame (h.signers.2 n x y a (by rw [up] at b; exact b)) e past c
      (fun R a b => ⟨R, by rw [up]; exact a, b, rfl, rfl⟩) (fun x a => g1.trans a) fun l => by rw [s4, g3, up]; exact ⟨rfl, rfl, fun _ => rfl⟩⟩
  · rw [s3, s4, g3, up]; exact h.links
  · intro R a; obtain ⟨_, _, _, y⟩ := h.run R a; rw [g1, g2, g3, s5, Option.mem_def.1 a]; exact y.named
  · intro a; rw [g1, g2, g3]; exact ⟨(h.plain a).1.group, (h.plain a).1.log, (h.plain a).1.links⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
