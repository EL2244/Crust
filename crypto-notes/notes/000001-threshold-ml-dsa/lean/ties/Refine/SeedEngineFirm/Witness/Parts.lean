import Refine.SeedEngineFirm.Witness.Plays.Whole
import Refine.SeedEngineFirm.Proof.Honest.Batch
/-! # The witness on mirrors of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plays
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Refine.SeedEngineFirm.Proof.Safe (batch_of)
variable {aes : Cipher} {k : keys.Keys} {x y : Member}

theorem taking {b o} (h : Batched aes k x) (l : b.length ≤ 2 ^ 31) (e : x.take aes k b = .ok (o, y)) : Batched aes k y := by
  have := @usize_big
  obtain ⟨s, rfl⟩ : ∃ s : Slice U8, bytes s.val = b := ⟨.from (unbytes b) (by simp; omega), by simp⟩
  exact .step _ _ h (.inr ⟨s, .inl ⟨_, e⟩⟩)
theorem played (h : Mine k) {c} {kid : Array U8 64#usize} (C : IsCrew k (bytes kid.val) 15 c) (M : Manned four c) :
    ∃ x, Batched aes k x ∧ x.plan = B ∧ x.rid.length = 64 ∧ Opened x.mem := by
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  obtain ⟨s, q, lq, a, e, he, h0⟩ := starts (aes := aes) h kid C (bytes z.to_slice.val) (bytes z.val)
  have x2 {root : Bytes} (l : root.length = 64) := Batched.step _ _ (taking (.start c s q _ B z _ _ firmB M lq h0) (by omega) (take_root h l))
    (.inl ⟨_, send_entry h⟩)
  obtain ⟨m, dm, h3⟩ := take_list (aes := aes) (c := c) h he
  obtain ⟨u, own, lo, h4⟩ := send1 (aes := aes) (c := c) h dm
  have x4 := Batched.step _ _ (taking (x2 (digest_length ..)) (by simp [he.reads.1]) h3) (.inl ⟨_, h4⟩)
  obtain ⟨m', om, h5⟩ := take1 (aes := aes) (c := c) h dm lo lo lo lo (r4 := [0]) (by simp [decode, unpackBits, number])
  exact ⟨_, taking x4 (by simp [lo]) h5, rfl, digest_length .., om⟩
theorem keptB : keptAs B 0 = none ∧ keptAs B 1 = none ∧ keptAs B 2 = some (4, 1) ∧ keptAs B 3 = none := by
  simp [keptAs, b1, b2, List.range_succ, keptBy, noteStep, keptStep, Build.word_val, vec_val]
theorem needsB {g : Glass} (p : g.plan = B) (n : ∀ w, g.mem.points w = .none) (w) : Needs g [2] w ↔ w = 2 ∨ w = 1 := by
  have r2 : g.reads 2 = [1] := by simp [Glass.reads, p, keptB]
  have r1 : g.reads 1 = [] := by
    rw [Glass.reads, p, keptB.2.1, Option.elim_none, Glass.bent, p, Mirror.bent_operands (by simp [b1]), b7.2.2.2.1]; rfl
  have a : Needs g [2] 2 := .wanted (by simp) (by simp [n, Vec.There])
  refine ⟨fun c => ?_, by rintro (rfl | rfl); exacts [a, .read a (by simp [r2]) (by simp [n, Vec.There])]⟩
  induction c with
  | wanted a => exact .inl (by simpa using a)
  | read _ a _ ih => rcases ih with rfl | rfl <;> simp_all
theorem formB {g : Glass} (p : g.plan = B) (n : ∀ w, g.mem.points w = .none) {keys names} (ok : keys.isNone = g.shadow) (hn : 0 < names.length)
    (r : g.shadow = true → ∃ l, g.mem.publics 4 = .k l) : let z := (g.form aes keys names [2]).2; z.shadow = g.shadow ∧ (z.mem.points 2).There := by
  have d1 : SeedEngineFirm.IsDrawn B 1 := ⟨_, _, b7.2.2.2.1⟩
  have t (k) := Mirror.drawn_there (aes := aes) (k := k) (nm := names) d1
  have N := needsB p n
  unfold Glass.form
  dsimp only
  rw [if_pos ⟨ok, fun _ w hw G a e => by
    rcases (N w).1 hw with rfl | rfl <;> rw [p] at e ⊢
    · simp [b7] at e
    · rwa [((batch_of firmB b1.2.2.2.2.2.2.2.1).draw.2.regions _ (by
        obtain ⟨rfl, -⟩ := Op.Drawn.inj (b7.2.2.2.1.symm.trans e); simp [B, A6, region, vec_val, Build.word_val])).1]⟩]
  obtain ⟨_, _ | _, m⟩ := g <;> subst p
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (show keys.isSome by simpa using ok)
    simp [N, b1, List.range_succ, Glass.formOne, keptB, d1, Glass.setPoint, drawnBy, t]
  · obtain ⟨l, e⟩ := r rfl
    simp [N, b1, List.range_succ, Glass.formOne, keptB, d1, Glass.setPoint, Check.shownAt, b2, keptStep, Build.word_val, zeroAt, b7, Vec.zero, Vec.There,
      show m.publics 4 = _ from e, Vec.add]
theorem partsMet : PartsMet := fun W => by
  obtain ⟨k, c, kid, f, h, C, M⟩ := keys_exist
  obtain ⟨x, R, p, l, O⟩ := played (aes := default) h C M
  have K := Keys.either_of f
  have E : Entered x.plan := by simp [Entered, dealers, p, b1]
  have hP := firmMirrored_holds _ firmB
  obtain ⟨X, A, L⟩ := Rows.lawful default
  obtain ⟨r, a⟩ := Safe.reached_acts (startsFirm Rows.below) growsFirm (takesFirm Proof.others Rows.below) (sendsFirm Proof.others Rows.below)
    (endsFirm Rows.below) opening W X A L (Parts.batched_reached K R)
  obtain ⟨_, -, m1, -⟩ := WP.spec_imp_exists (mirrors_holds W B hP).1
  obtain ⟨_, -, m2, -⟩ := WP.spec_imp_exists ((mirrors_holds W B hP).2.1 r x.mem.publics (a.fixed.1.trans p) (p ▸ a.store.publics))
  obtain ⟨s, es⟩ : ∃ s : Slice (Array U8 64#usize), s.val.map (bytes ·.val) = [x.rid] :=
    ⟨.from [.from (unbytes x.rid) (by simpa using l)] (by scalar_tac), by simp⟩
  have sv : SeedEngineFirm.Serves B (some k) := fun _ e => Option.some.inj e ▸ ⟨Rows.seeded K, h.2.1⟩
  have u := formB (aes := default) (g := .holder B) (keys := some k) (names := [x.rid]) rfl (fun _ => rfl) rfl (by simp) nofun
  have v := formB (aes := default) (g := .onReplies B x.mem.publics) (keys := none) (names := [x.rid]) rfl (fun _ => rfl) rfl (by simp) fun _ => by
    have s : IsShown B 4 .Bit 1 := by simp [IsShown, IsPicks, B, A6, shown, vec_val]
    obtain ⟨_, _, e, _⟩ := (s.2.1 ▸ (p ▸ a.store).publics.at s.1 s.2.2.2).bit (O.2.2.1 4 (by omega))
    exact ⟨_, e⟩
  exact ⟨default, k, x, ((Glass.holder B).form default (some k) [x.rid] [2]).2, ((Glass.onReplies B x.mem.publics).form default none [x.rid] [2]).2,
    ⟨X, A, L⟩, K, p ▸ finishedB, R, E, .form _ _ _ _ (p ▸ .holder) fun _ => ⟨rfl, rfl⟩, .form _ _ _ _ (p ▸ .shadow _ fun _ _ => rfl) nofun,
    u.1, v.1, es ▸ Rows.form_typed W hP ⟨_, m1⟩ sv (by simp [Glass.holder, b1]), es ▸ Rows.form_typed W hP ⟨_, m2⟩ nofun (by simp [Glass.onReplies, b1]),
    fun w hw => by rw [p] at hw ⊢; rw [b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hw; interval_cases w <;> simp [b7],
    2, by simp [p, b1], by simp [p, keptB], u.2, v.2, O.2.1⟩

end Refine.SeedEngineFirm.Met.Plays
namespace Refine.SeedEngineFirm.Proof
theorem partsMet : Met.PartsMet := Met.Plays.partsMet
end Refine.SeedEngineFirm.Proof
