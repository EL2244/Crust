import Rime.Mldsa87.Masked.Proof.HashBytes.Clean
import Rime.Mldsa87.Proof.HashBytes.Order
import Rime.Mldsa87.Witness.Game.CarryKey
import Rime.Mldsa87.Witness.GameControlsStatement
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
variable {ρ : Row} {W : World ρ.n}
def BareStore (s : Store ρ W) : Prop := ∀ hd v c, s.revealed hd = some (v, c) → Bare c.mu
section
variable (w : Wire (setting ρ W)) (hn : ρ.n ≤ 8) (ht : ρ.t ≤ 8) (hk : ρ.K ≤ 900) (hf : w.pre.length ≤ 16)
include hn ht hk hf
theorem proper_sign (g a hd sd s) (ok : BareStore s) : Proper (GoodAsk (Joined.code w)) RareAsk (Model.session g a (.sign hd sd) s)
    fun o => BareStore o.2.1 := by
  rw [Model.session]; split
  · rename_i v c e
    have gone : BareStore { s with revealed := update s.revealed hd none } := fun u v c m => by
      dsimp only at m; rw [update_apply] at m; split_ifs at m; exact ok _ _ _ m
    refine safe_then (safe_each fun _ => proper_ite (fun _ => Joined.tame_H w hn ht hk hf _ trivial nofun) fun _ => trivial)
      fun o => proper_ite (fun _ => ?_) fun _ => gone
    refine proper_bind (proper_each fun _ => Joined.proper_steer (fine_ask (Joined.code w)) _ _ _ (ok hd v c e) _) fun p hp =>
      proper_ite (fun _ => safe_then (Joined.tame_H w hn ht hk hf _ (fun m => ?_) nofun) fun X =>
        safe_then (safe_each fun m => proper_elim (fun _ => trivial) fun _ _ => Joined.tame_share w hn ht hk hf ..) fun z => gone) fun _ => gone
    show List.length ((p m).elim _ _) = 64
    cases e : p m with
    | none => exact List.length_replicate
    | some y => exact (hp m y e).2
  · exact ok
theorem proper_session (r g a y s) (half : ¬ Half g.rho) (ok : BareStore s) :
    Proper (GoodAsk (Joined.code w)) RareAsk (Controls.session r g a y s) fun o => BareStore o.2.1 := by
  cases y with
  | offer => rw [Controls.session]; exact safe_then (Joined.tame_offer w hn ht hk hf) fun _ => ok
  | commit u salt =>
    rw [Controls.session]
    have k : BareStore (if r.offer then { s with offered := update s.offered u false } else s) := by split <;> exact ok
    exact proper_ite (fun _ => safe_then (Joined.tame_values w hn ht hk hf ..) fun _ => proper_ite (fun _ => safe_then (Joined.tame_offer w hn ht hk hf)
      fun _ => k) fun _ => k) fun _ => ok
  | reveal u S cms sum ctx M =>
    rw [Controls.session]; split
    · have k : BareStore (if r.once then { s with committed := update s.committed u none } else s) := by split <;> exact ok
      refine proper_ite (fun _ => proper_ite (fun _ => ?_) fun _ => k) fun _ => ok
      refine proper_bind (proper_digest (fine_ask (Joined.code w)) half _) fun mu b => safe_then
        (Joined.tame_H w hn ht hk hf _ trivial fun _ _ _ _ _ e => by cases e; exact b.1) fun ct => proper_pure fun u' v c m => ?_
      dsimp only at m; rw [update_apply] at m; split_ifs at m
      · cases m; exact b
      · exact ok _ _ _ m
    · exact ok
  | sign u sd =>
    rw [Controls.session]
    exact proper_map (proper_mono (proper_sign w hn ht hk hf g a u sd s ok) fun o k => by dsimp only; split <;> assumption)
end
def Marked (s : Model.State ρ W) : Prop := ∃ a ∈ s.processes, Half a.1.rho
structure Kept (s : Model.State ρ W) : Prop where
  label : ∀ p ∈ s.description, p.name.length < 256
  runs : ∀ y ∈ s.runs, ∀ a ∈ y.2, Shaped a
  kept : ∀ m, BareStore (s.kept m)
  free : ¬ Marked s
variable {w : Wire (setting ρ W)} (S : (Joined.code w).Sound) (z : Sizes w) (ht : ρ.t ≤ 8) (hk : ρ.K ≤ 900)
include S z
theorem proper_opening : Proper (Good (Joined.code w)) Whole.Rare setup fun y => Kept y.2 :=
  proper_bind (proper_sample _) fun _ _ => proper_bind (proper_each (P := fun _ _ => True) fun _ =>
    proper_ite (fun _ => proper_mono (tidy_H S z (x := .identity _) trivial) fun _ _ => trivial) fun _ => trivial) fun _ _ =>
    ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ _ _ _ m => (nomatch m), fun ⟨_, m, _⟩ => nomatch m⟩
theorem proper_tested (k least E f) {s : Model.State ρ W} (h : Kept s) (n : ¬ Half (Prod.fst f).recoveryData.publicValues.rho) :
    Proper (Good (Joined.code w)) Whole.Rare (tested k least E f s) fun _ => True :=
  proper_elim (fun _ => trivial) fun p m => proper_bind (tidy_check S z (h.label p m) _) fun _ u =>
    proper_elim (fun _ => trivial) fun g e => proper_bind (proper_pointOf (fine_ora S) (k := g.pk) (fun c => n ((u g e : g.rho = _) ▸ c)) ..) fun _ _ => trivial
omit z in
theorem proper_challenge {y : Bytes} (h : ¬ Headed y) : Proper (Good (Joined.code w)) Whole.Rare (challenge (W := W) y) fun _ => True :=
  proper_bind (fine_ora S y h) fun o _ => proper_map (proper_mono
    (fine_ora S _ (not_headed_short (by rw [take_length o (by omega)]))) fun _ _ => trivial)
include ht hk
theorem proper_move (r x) (y : Move ρ W) (s : Model.State ρ W) (h : Kept s) :
    Proper (Good (Joined.code w)) Whole.Rare (Controls.answer r x y s) fun o => Kept o.2 ∨ Marked o.2 := by
  cases y with
  | name p =>
    refine proper_pure (.inl ?_); dsimp only; split_ifs with c
    · exact ⟨by rintro _ ⟨⟩; exact c.2.1, h.runs, h.kept, h.free⟩
    · exact h
  | start i =>
    simp only [Controls.answer, Model.answer]; split
    · next p e =>
      refine proper_ite (fun _ => proper_bind (tidy_round1 S z (h.label p e) _ i) fun o k => .inl ⟨h.label, ?_, h.kept, h.free⟩) fun _ => .inl h
      refine List.forall_mem_append.2 ⟨h.runs, List.forall_mem_singleton.2 fun a m => ?_⟩
      obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact k y u
    · exact .inl h
  | deliver m c =>
    simp only [Controls.answer, Model.answer]; split
    · next p i a e e' =>
      refine proper_bind (tidy_round S z (h.label p e) x _ i (h.runs _ (List.mem_of_getElem? e') a rfl) c) fun o k =>
        .inl ⟨h.label, fun y u => (List.mem_or_eq_of_mem_set u).elim (h.runs y) ?_, h.kept, h.free⟩
      rintro rfl b v
      obtain ⟨y, u, w⟩ := Option.bind_eq_some_iff.1 v; exact k y u b w
    · exact .inl h
  | recover i c =>
    simp only [Controls.answer, Model.answer]; split
    · next p e => exact proper_ite (fun _ => proper_bind (tidy_recover S z (h.label p e) _ i c) fun o _ =>
        (Classical.em _).symm.imp_left fun n => ⟨h.label, h.runs, h.kept, n⟩) fun _ => .inl h
    · exact .inl h
  | ack i gid =>
    simp only [Controls.answer, Model.answer]
    exact proper_ite (fun _ => proper_bind (proper_sample _) fun _ _ => proper_map (proper_mono (tidy_sign S z ..) fun _ _ => .inl h))
      fun _ => .inl h
  | request m y =>
    simp only [Controls.answer]; split
    · next g a e =>
      refine proper_map (proper_mono (proper_via (proper_held S a) (proper_session w z.few ht hk z.pre r g _ y _
        (fun k => h.free ⟨_, List.mem_of_getElem? e, k⟩) (h.kept _))) fun o k => .inl ⟨h.label, h.runs, fun j => ?_, h.free⟩)
      dsimp only; rw [update_apply]; split_ifs
      · exact k
      · exact h.kept j
    · exact .inl h
end Rime.Mldsa87.MaskedForm.Witness
