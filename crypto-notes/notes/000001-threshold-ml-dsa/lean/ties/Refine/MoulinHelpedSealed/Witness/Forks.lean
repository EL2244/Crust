import Refine.MoulinHelpedSealed.Forks
import Refine.MoulinHelpedSealed.Witness.Met
import Refine.MoulinHelpedSealed.Witness.Wins
/-! # The count of forks can be met, and a replay is a fork -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
theorem idle_same (N : Setting G V) K r (e : ℕ → ℕ) (win : Goal (layered N.form) α) (a : α) :
    chanceForked N K r e win (fun _ => pure a) = chance N K r win fun _ => pure a := by
  unfold chanceForked chance play playWith
  congr 1; funext d; congr 2; funext y
  refine ((PMF.pure_bind ..).trans ?_).trans (PMF.pure_bind ..).symm
  congr 1; funext b
  refine propext (or_congr Iff.rfl (and_congr Iff.rfl ⟨fun _ _ _ _ _ _ _ _ _ m => ?_, fun _ _ _ _ _ _ _ _ _ m => ?_⟩)) <;> simp at m
theorem idle_few (N : Setting G V) K r (win : Goal (layered N.form) α) (a : α) :
    chanceFew N K r win (fun _ => pure a) = chance N K r win fun _ => pure a := by
  unfold chanceFew chance play playWith
  congr 1; funext d; congr 2; funext y
  refine ((PMF.pure_bind ..).trans ?_).trans (PMF.pure_bind ..).symm
  congr 1; funext b
  refine propext (or_congr Iff.rfl (and_congr Iff.rfl ⟨fun _ _ _ _ _ _ _ _ _ m => ?_, fun _ _ _ _ _ _ _ _ _ m => ?_⟩)) <;> simp at m
theorem after_map {β γ δ : Type} (r : Result β) (f : β → Option γ) (g : γ → δ) : (after r f).map g = after r fun x => (f x).map g := by
  unfold after; split <;> rfl
theorem same_mark (N : Setting G V) (X : Tables) (i : Party G) (store : Store G) (d d' : Bench G V) (h : d.armed = d'.armed) (p p' : ℕ) (e : Seat G) (y : Feed) :
    (feeds N X i store d p e y).map (·.1) = (feeds N X i store d' p' e y).map (·.1) := by
  unfold feeds
  dsimp only
  split
  · rw [after_map, after_map]; congr 1; funext ⟨r, s⟩; dsimp only; split <;> rfl
  · rw [after_map, after_map]; rfl
  · rw [after_map, after_map]; rfl
  · split
    · rw [h]; split
      · split <;> (rw [after_map, after_map]; congr 1; funext x; split <;> rfl)
      · rfl
    · rfl
  · split
    · rw [after_map, after_map]; congr 1; funext x; split <;> rfl
    · rw [after_map, after_map]; congr 1; funext x; split <;> rfl
    · rfl
  · rfl
theorem others_stay (N : Setting G V) (X : Tables) (i : Party G) (store : Store G) (d : Bench G V) (p p' : ℕ) (ne : p' ≠ p) (e : Seat G) (y : Feed) {z}
    (h : feeds N X i store d p e y = some z) : z.2.armed = d.armed ∧ z.2.procs p' = d.procs p' := by
  unfold feeds at h
  dsimp only at h
  split at h
  · obtain ⟨⟨r, s⟩, h⟩ := after_some h; dsimp only at h; split at h <;> cases h <;> exact ⟨rfl, update_of_ne ne ..⟩
  · obtain ⟨_, h⟩ := after_some h; cases h; exact ⟨rfl, update_of_ne ne ..⟩
  · obtain ⟨_, h⟩ := after_some h; cases h; exact ⟨rfl, update_of_ne ne ..⟩
  · split at h
    · split at h
      · split at h <;> (obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> exact ⟨rfl, update_of_ne ne ..⟩)
      · cases h; exact ⟨rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> exact ⟨rfl, update_of_ne ne ..⟩
    · obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> exact ⟨rfl, update_of_ne ne ..⟩
    · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
theorem replay_forks (N : Setting G V) (X : Tables) (i : Party G) (store : Store G) (d : Bench G V) (p p' : ℕ) (ne : p' ≠ p) (e : Seat G) (y : Feed)
    (hp : d.procs p = some e) (hp' : d.procs p' = none) {z} (h : feeds N X i store d p e y = some z) :
    ∃ d₁ d₂ d₃, step N X i store d (.inr (.copy p p')) = some ((.nothing, none), d₁) ∧ step N X i store d₁ (.inr (.feed p y)) = some (z.1, d₂) ∧
      step N X i store d₂ (.inr (.feed p' y)) = some (z.1, d₃) := by
  let d₁ : Bench G V := { d with procs := update d.procs p' (some e) }
  have a : d₁.procs p = some e := (update_of_ne ne.symm ..).trans hp
  have u := same_mark N X i store d₁ d rfl p p e y
  rw [h] at u
  obtain ⟨⟨w, d₂⟩, q, r⟩ := Option.map_eq_some_iff.1 u
  have s := others_stay N X i store d₁ p p' ne e y q
  have b : d₂.procs p' = some e := s.2.trans (update_self ..)
  have v := same_mark N X i store d₂ d s.1 p' p e y
  rw [h] at v
  obtain ⟨⟨w', d₃⟩, q', r'⟩ := Option.map_eq_some_iff.1 v
  refine ⟨d₁, d₂, d₃, by simp [step, hp, hp', d₁], ?_, ?_⟩
  · simp only [step, a, Option.elim]; rw [q]; exact congrArg (fun x => some (x, d₂)) r
  · simp only [step, b, Option.elim]; rw [q']; exact congrArg (fun x => some (x, d₃)) r'
theorem twice_is_fork {D : Form G V} (w : Log (layered D)) (i : Party G) r x r' x' u u' t rid n :
    ¬ (ages ((w.add (.step i r x (u, some (t, rid, n)) [])).add (.step i r' x' (u', some (t, rid, n)) [])) i rid).Nodup := by
  simp [ages, Log.add]
theorem joined (N : Setting G V) (X : Tables) (w : World N) (i : Party G) run p p' e y z t rid n (ne : p' ≠ p)
    (hp : (w.bench i).procs p = some e) (hp' : (w.bench i).procs p' = none) (hz : feeds N X i (w.store i) (w.bench i) p e y = some z)
    (mark : z.1.2 = some (t, rid, n)) (honest : ¬ w.log.Corrupt i) (si : i ∈ t.signers \ G.corrupt)
    (s : Short (G := G) (V := V) (.inr (.feed p y))) (s' : Short (G := G) (V := V) (.inr (.feed p' y))) :
    let w₁ := (World.move X (.step i run (.inr (.copy p p'))) w).2
    let w₂ := (World.move X (.step i run (.inr (.feed p y))) w₁).2
    let w₃ := (World.move X (.step i run (.inr (.feed p' y))) w₂).2
    ¬ Forked N.form w₃.log fun _ => 0 := by
  obtain ⟨d₁, d₂, d₃, a, b, c⟩ := replay_forks N X i (w.store i) (w.bench i) p p' ne e y hp hp' hz
  intro w₁ w₂ w₃
  have keep (v : Log (layered N.form)) x u (hv : ¬ v.Corrupt i) : ¬ (v.add (.step i run x u [])).Corrupt i := by
    simpa [Log.Corrupt, Log.add] using hv
  have e₁ : w₁ = { w with log := w.log.add (.step i run (.inr (.copy 0 0)) (.nothing, none) []), bench := update w.bench i d₁ } := by
    simp only [w₁, World.move]; rw [if_pos ⟨trivial, honest, by simp⟩, a]; rfl
  have e₂ : w₂ = { w₁ with log := w₁.log.add (.step i run (.inr (.copy 0 0)) z.1 []), bench := update w₁.bench i d₂ } := by
    simp only [w₂, World.move]; rw [if_pos ⟨s, by rw [e₁]; exact keep _ _ _ honest, by simp⟩]
    have : step N X i (w₁.store i) (w₁.bench i) (.inr (.feed p y)) = some (z.1, d₂) := by rw [e₁]; simpa using b
    rw [this]; rfl
  have e₃ : w₃.log = w₂.log.add (.step i run (.inr (.copy 0 0)) z.1 []) := by
    simp only [w₃, World.move]; rw [if_pos ⟨s', by rw [e₂, e₁]; exact keep _ _ _ (keep _ _ _ honest), by simp⟩]
    have : step N X i (w₂.store i) (w₂.bench i) (.inr (.feed p' y)) = some (z.1, d₃) := by rw [e₂, e₁]; simpa using c
    rw [this]; rfl
  have ez : z.1 = (z.1.1, some (t, rid, n)) := Prod.ext rfl mark
  intro F
  rw [e₃, e₂, ez] at F
  have := F i run (.inr (.copy 0 0)) z.1.1 t rid n [] (by simp [Log.add])
  exact twice_is_fork w₁.log i run _ run _ _ _ t rid n
    (by_contra fun u => (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 this)) si) u)
theorem open_any (N : Setting G V) (X : Tables) (i : Party G) (store : Store G) (d d₁ d' : Bench G V) p p' task period seed w e
    (hp : d.procs p = none) (hp' : d'.procs p' = none) (h : opens N X i store d p task period seed = some (w, d₁)) (he : d₁.procs p = some e) :
    opens N X i store d' p' task period seed = some (w, { d' with procs := update d'.procs p' (some e) }) ∧ d₁ = { d with procs := update d.procs p (some e) } ∧ w.2 = none := by
  unfold opens at h ⊢; dsimp only at h ⊢
  rw [hp] at h; rw [hp']
  generalize (List.find? _ _).bind _ = o at h ⊢
  rcases o with _ | ⟨a, key, v⟩
  · cases h; rw [hp] at he; cases he
  · dsimp only at h ⊢
    unfold after at h ⊢
    split at h
    swap; · cases h
    rename_i h₁; rw [dif_pos h₁]
    generalize h₁.choose = o at h ⊢
    rcases o with _ | share
    · cases h
    dsimp only at h ⊢
    split at h
    swap; · cases h
    rename_i h₂; rw [dif_pos h₂]
    split at h
    swap; · cases h
    rename_i h₃; rw [dif_pos h₃]
    generalize h₃.choose = o at h ⊢
    rcases o with ⟨s, m⟩ | a
    · dsimp only at h ⊢
      split at h
      · cases h
      rename_i hm; rw [if_neg hm]
      obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 h; cases h
      rw [ht]
      have he' : e = ⟨t, none, 0, .batch s⟩ := by simpa using he.symm
      exact ⟨by simp [he'], by simp [he'], rfl⟩
    · cases h; rw [hp] at he; cases he
theorem late_repeat (N : Setting G V) (X : Tables) (w : World N) (i : Party G) run p p' task period seed u d₁ e y z t rid n (ne : p' ≠ p)
    (hp : (w.bench i).procs p = none) (hp' : (w.bench i).procs p' = none)
    (ho : opens N X i (w.store i) (w.bench i) p task period seed = some (u, d₁)) (he : d₁.procs p = some e) (hz : feeds N X i (w.store i) d₁ p e y = some z)
    (mark : z.1.2 = some (t, rid, n)) (honest : ¬ w.log.Corrupt i) (si : i ∈ t.signers \ G.corrupt)
    (o : Short (G := G) (V := V) (.inr (.open p task period seed))) (o' : Short (G := G) (V := V) (.inr (.open p' task period seed)))
    (s : Short (G := G) (V := V) (.inr (.feed p y))) (s' : Short (G := G) (V := V) (.inr (.feed p' y))) :
    let w₁ := (World.move X (.step i run (.inr (.open p task period seed))) w).2
    let w₂ := (World.move X (.step i run (.inr (.feed p y))) w₁).2
    let w₃ := (World.move X (.step i run (.inr (.open p' task period seed))) w₂).2
    let w₄ := (World.move X (.step i run (.inr (.feed p' y))) w₃).2
    ¬ Forked N.form w₄.log fun _ => 0 := by
  have st := others_stay N X i (w.store i) d₁ p p' ne e y hz
  obtain ⟨-, ed, un⟩ := open_any N X i (w.store i) (w.bench i) d₁ (w.bench i) p p task period seed u e hp hp ho he
  have free : z.2.procs p' = none := by rw [st.2, ed]; exact (update_of_ne ne ..).trans hp'
  obtain ⟨o₃, -, -⟩ := open_any N X i (w.store i) (w.bench i) d₁ z.2 p p' task period seed u e hp free ho he
  let d₃ : Bench G V := { z.2 with procs := update z.2.procs p' (some e) }
  have v := same_mark N X i (w.store i) d₃ d₁ st.1 p' p e y
  rw [hz] at v
  obtain ⟨⟨w', d₄⟩, q', r'⟩ := Option.map_eq_some_iff.1 v
  intro w₁ w₂ w₃ w₄
  have keep (v : Log (layered N.form)) x u (hv : ¬ v.Corrupt i) : ¬ (v.add (.step i run x u [])).Corrupt i := by
    simpa [Log.Corrupt, Log.add] using hv
  have e₁ : w₁ = { w with log := w.log.add (.step i run (.inr (.copy 0 0)) u []), bench := update w.bench i d₁ } := by
    simp only [w₁, World.move]; rw [if_pos ⟨o, honest, by simp⟩]; simp only [step]; rw [ho]; rfl
  have e₂ : w₂ = { w₁ with log := w₁.log.add (.step i run (.inr (.copy 0 0)) z.1 []), bench := update w₁.bench i z.2 } := by
    simp only [w₂, World.move]; rw [if_pos ⟨s, by rw [e₁]; exact keep _ _ _ honest, by simp⟩]
    have : step N X i (w₁.store i) (w₁.bench i) (.inr (.feed p y)) = some z := by rw [e₁]; simp [step, he, hz]
    rw [this]; rfl
  have e₃ : w₃ = { w₂ with log := w₂.log.add (.step i run (.inr (.copy 0 0)) u []), bench := update w₂.bench i d₃ } := by
    simp only [w₃, World.move]; rw [if_pos ⟨o', by rw [e₂, e₁]; exact keep _ _ _ (keep _ _ _ honest), by simp⟩]
    have : step N X i (w₂.store i) (w₂.bench i) (.inr (.open p' task period seed)) = some (u, d₃) := by rw [e₂, e₁]; simpa [step] using o₃
    rw [this]; rfl
  have e₄ : w₄.log = w₃.log.add (.step i run (.inr (.copy 0 0)) z.1 []) := by
    simp only [w₄, World.move]; rw [if_pos ⟨s', by rw [e₃, e₂, e₁]; exact keep _ _ _ (keep _ _ _ (keep _ _ _ honest)), by simp⟩]
    have b : d₃.procs p' = some e := update_self ..
    have : step N X i (w₃.store i) (w₃.bench i) (.inr (.feed p' y)) = some (z.1, d₄) := by
      rw [e₃, e₂, e₁]; simp only [step, update_self, b, Option.elim]; rw [q']; exact congrArg (fun x => some (x, d₄)) r'
    rw [this]; rfl
  have ez : z.1 = (z.1.1, some (t, rid, n)) := Prod.ext rfl mark
  have eu : u = (u.1, none) := Prod.ext rfl un
  intro F
  rw [e₄, e₃, e₂, ez, eu] at F
  have := F i run (.inr (.copy 0 0)) z.1.1 t rid n [] (by simp [Log.add])
  have nd := by_contra fun u => (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 this)) si) u
  simp [ages, Log.add] at nd
theorem forks_met_of (met : Met) : ForksMet := fun wide => by
  obtain ⟨G, N, X, a, b, c, s, k, f, y, my, key, mk, p, pos, top, cnt, -⟩ := met wide
  obtain ⟨G', N', K, -, -, -, f', s', k', -, -, w⟩ := wins wide
  exact ⟨⟨G, N, X, a, b, c, s, k, f, fun ρ h => ((s.laid.ok.2 ρ).2.2.resolve_left h.ne_empty).1.2, top, pos, cnt, y, my, key, mk, p⟩, G', N', K, f', s', k',
    fun e r level => ⟨(idle_same N' K r e _ f').symm ▸ w r level, (idle_few N' K r _ f').symm ▸ w r level⟩⟩
/-- Four parties at T = 3 and f = 1, one of them corrupt. -/
def quad : Setup := ⟨4, 2 ^ 62, 1, 2 ^ 59, 1, 2 ^ 64, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem quad_on0 : quad.members 0 = univ := by ext j; simp [Setup.members, quad]
theorem quad_onne {ρ : ℕ} (h : ρ ≠ 0) : quad.members ρ = ∅ := by
  apply eq_empty_of_forall_notMem; intro j hj; rw [Setup.members, mem_filter] at hj; exact h hj.2.symm
theorem quad_ok : quad.Ok := by
  refine ⟨fun j => ⟨by simp [quad], by have := j.2; simp only [quad] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · exact (card_le_card inter_subset_right).trans (by simp [quad])
  · by_cases h : ρ = 0
    · subst h; right; rw [quad_on0]; exact ⟨by simp [quad], by show 3 ≤ #(univ : Finset (Fin 4)); simp, rfl⟩
    · left; exact quad_onne h
set_option exponentiation.threshold 2100 in
theorem count_met : CountMet := fun wide => by
  refine ⟨quad, ⟨.ret ((), fun _ => false), fun _ _ => 3, 0, Refine.Helped.Witness.committeeBytes 4 0, fun _ => List.ofFn (0 : Dig)⟩, 0, 0, 0,
    ⟨⟨quad_ok, fun ρ => ?_⟩, ?_, fun _ => List.length_ofFn, wide⟩, ⟨quad_ok, ⟨trivial, trivial, trivial, trivial, by norm_num [quad], by norm_num [quad], by norm_num [quad]⟩,
      ⟨by norm_num [quad], by norm_num [quad], by norm_num [quad], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, quad]⟩,
    ⟨_, mem_inter.2 ⟨by show _ ∈ quad.members 0; rw [quad_on0]; exact mem_univ _, mem_singleton_self _⟩⟩, fun _ _ => by simp [quad]⟩
  · by_cases h : ρ = 0
    · rw [h, quad_on0]; decide
    · rw [quad_onne h]; simp
  · show Formed 3 #(quad.members 0) 1 _
    rw [quad_on0, card_univ, Fintype.card_fin]
    exact Refine.Helped.Witness.committee_formed (n := 4) 0 (by norm_num)
theorem replays : ReplayForks := fun _ _ N X i p p' ne => ⟨fun w run e y z t rid n => joined N X w i run p p' e y z t rid n ne,
  fun w run task period seed u d₁ e y z t rid n a b c d f g h k l => late_repeat N X w i run p p' task period seed u d₁ e y z t rid n ne a b c d f g h k l l⟩
end Refine.MoulinHelpedSealed
