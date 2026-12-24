import MoulinUnaided.Proof.Box.KeepBaseBox
import MoulinUnaided.Proof.Box.KeepBaseStart
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D D' : Duo G} {r of : ℕ} {j h : Party G} {u : Run G} {k : KeyState}

theorem Duo.init_facts (G : Setup) (O : Table) : (Duo.init : Duo G).Facts O where
  counts := ⟨rfl, rfl, zero_le, zero_le, zero_le, zero_le⟩
  keys := nofun
  runs := nofun
  recs := nofun
  shaped := nofun
  serving := nofun
  pooled := nofun
  started := nofun
  waved := nofun
  apart := .nil
  signed := nofun
  tags := nofun
  plain := nofun
  wavy := nofun
  weights := nofun
  seated := nofun
  guessed := nofun
  sound := ⟨0, nofun, nofun, nofun⟩
theorem Duo.Facts.hidden_le (F : D.Facts O) : D.1.s.hidden ≤ D.1.s.met := by
  cases e : D.1.s.requests with
  | nil => simp [State.hidden, e]
  | cons a _ =>
    obtain ⟨P, key, e'⟩ := F.started a (e ▸ List.mem_cons_self)
    exact le_of_add_le_right (F.keys _ (holder_mem (F.has e').lt)).2.2.2.2.2.2
theorem Duo.Facts.takes (F : D.Facts O) {P key} (t : D.1.s.Takes P key) (hl : lead P = some h) : D.Has O key :=
  F.recs _ (t.2.2 h (lead_mem hl))
theorem Duo.Facts.cls (F : D.Facts O) {key} (x : D.Has O key) : (D.holder key.of).cls = G.cls key.home := by
  obtain ⟨u, e, -, e1, e2⟩ := x.run
  rw [← e1, ← e2]; exact (F.runs _ u e).cls
namespace Keep
theorem holder_append (e : D'.2 = D.2 ++ [k]) (lt : of < D.2.length) : D'.holder of = D.holder of := by
  simp only [Duo.holder, e, List.getD, List.getElem?_append_left lt]
theorem told_old {t : ℕ → Told} {n : ℕ} {x} (lt : r < n) : update t n x r = t r := update_of_ne lt.ne ..
theorem runs_old {l : List (Run G)} (lt : r < l.length) : (l ++ [u])[r]? = l[r]? := List.getElem?_append_left lt
theorem mem_lookup {γ : Type} {x : List (ℕ × γ)} {n y} (e : x.lookup n = some y) : (n, y) ∈ x := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
theorem lookup_none {γ : Type} {x : List (ℕ × γ)} {n} (e : ∀ y ∈ x, y.1 ≠ n) : x.lookup n = none :=
  List.lookup_eq_none_iff.2 fun y hy => by simpa using (e y hy).symm
theorem grows_set {t} (e : D'.2 = D.2.set of k) (lt : of < D.2.length)
    (same : k.cls = (D.holder of).cls ∧ k.s = (D.holder of).s ∧ k.shown = (D.holder of).shown ∧ k.live = (D.holder of).live)
    (runs : D'.1.s.runs = D.1.s.runs ++ [u]) (told : D'.1.told = update D.1.told D.1.s.runs.length t)
    (tags : D'.1.s.tags = D.1.s.tags) (found : D'.1.found = D.1.found) : D.Grows D' where
  len := by simp [e]
  key i _ := by
    rw [holder_set e lt]
    split_ifs with c
    · exact c ▸ same
    · exact ⟨rfl, rfl, rfl, rfl⟩
  runs r lt := by rw [runs, runs_old lt]
  told r lt := by rw [told, told_old lt]
  tags := tags ▸ List.Subset.refl _
  found := found ▸ List.Subset.refl _
theorem mus_set (e : D'.2 = D.2.set of k) (lt : of < D.2.length) (same : k.tries.mus = (D.holder of).tries.mus) :
    ∀ i : ℕ, ∀ k' ∈ D'.2[i]?, ∀ mu ∈ k'.tries.mus, ∃ k'' ∈ D.2[i]?, mu ∈ k''.tries.mus := fun i k' hk mu hm => by
  rcases set_cases (e ▸ hk :) with ⟨rfl, rfl⟩ | ⟨-, hk⟩
  · exact ⟨_, Duo.holder_at lt, same ▸ hm⟩
  · exact ⟨k', hk, hm⟩
end Keep

theorem Duo.Facts.made (F : D.Facts O) {ρ id fair held own two} {t : Told} (hl : lead (G.on ρ) = some h)
    (cap : D.1.s.made < G.R) (cls : k.cls = G.cls ρ) (key : ∃ e, k.s = keyOf e) (live : ∀ x ∈ k.live, Common.image x.1.A k.s = x.2)
    (runs : ∃ x, k.runs = [(0, x)]) (tries : k.tries = ⟨[], []⟩)
    (gen : let A := O (.a (rhoOf t.ω)); let b := Moulin.Proof.bits (G.cls ρ).row k.s
      t.d = 0 ∧ (∃ qm, k.shown = some (qm, t.Tz) ∧ t.Tz = opened A k.s qm) ∧ t.bits = elem ![bitVals b 0, bitVals b 1, 0] ∧
      k.live = if Lives b t.Tz then some (⟨rhoOf t.ω, A, high (reduced t.Tz)⟩, reduced t.Tz) else none) :
    Duo.Facts O ({ D.1 with s := (D.1.s.addKeygen ρ id fair held own two).2, told := update D.1.told D.1.s.runs.length t },
      D.2 ++ [k]) := by
  set D' : Duo G := (_, D.2 ++ [k])
  have c := F.counts
  dsimp only at c
  have new : D'.holder D.1.s.made = k := holder_eq (c.1 ▸ List.getElem?_concat_length)
  have g : D.Grows D' := ⟨by simp [D'], fun of lt => by rw [holder_append rfl lt]; exact ⟨rfl, rfl, rfl, rfl⟩,
    fun r lt => runs_old lt, fun r lt => told_old lt, List.Subset.refl _, List.Subset.refl _⟩
  refine F.of_start g rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun of lt _ _ _ => by rw [holder_append rfl lt])
    (fun of k' hk mu hm => ?_) ?_ (fun k' hk => ?_) ⟨?_, new ▸ cls, Option.isSome_iff_exists.2 ⟨h, hl⟩, ?_, nofun, nofun⟩
    (fun j t g => ?_) (fun j => ?_) (fun j _ => ?_) nofun
  · rcases lt_or_ge of D.2.length with lt | le
    · exact ⟨k', (List.getElem?_append_left lt).symm.trans hk, hm⟩
    · have : k' ∈ [k] := List.mem_of_getElem? ((List.getElem?_append_right le).symm.trans hk)
      rw [List.mem_singleton.1 this, tries] at hm; cases hm
  · show (D.2 ++ [k]).length = D.1.s.made + 1 ∧ (D.1.s.runs ++ [_]).length = D.1.s.made + 1 + D.1.s.batches + D.1.s.reshares ∧
      D.1.s.made + 1 ≤ _ ∧ D.1.s.batches ≤ _ ∧ D.1.s.reshares ≤ _ ∧ D.1.s.met ≤ _
    simp only [List.length_append, List.length_singleton]; omega
  · rw [show D'.1.s.runs.length = D.1.s.runs.length + 1 from List.length_append, show D'.1.s.reshares = D.1.s.reshares from rfl,
      show D'.1.s.batches = D.1.s.batches from rfl, show D'.1.s.met = D.1.s.met from rfl]
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨y1, y2, y3, y4, y5, y6⟩ := F.keys k' hk
      exact ⟨y1, y2, fun x hx => (y3 x hx).trans (by omega), y4, fun x hx => (y5 x hx).trans_le (by omega), y6⟩
    · obtain ⟨x, runs⟩ := runs
      rw [List.mem_singleton.1 hk, runs, tries]
      exact ⟨key, live, by simp, by simp, nofun, zero_le, by simpa using F.hidden_le⟩
  · show D.1.s.made < (D.2 ++ [k]).length
    simp [c.1]
  · rintro _ _ _ ⟨⟩
    have e : D'.1.told D.1.s.runs.length = t := update_self ..
    dsimp only
    rw [e, new]; exact gen
  all_goals (beta_reduce; split_ifs <;> simp [PartyRun.Shaped, Stage.First])

theorem Duo.Facts.handed (F : D.Facts O) {P key ρ id fair π held own two x} {t : Told} (hl : lead P = some h)
    (cap : D.1.s.reshares < G.Rh) (tk : D.1.s.Takes P key) (ne : ρ ≠ key.home) (cls : G.cls ρ = G.cls key.home) :
    Duo.Facts O ({ D.1 with s := (D.1.s.addReshare P key ρ id fair π held own two).2, told := update D.1.told D.1.s.runs.length t },
      D.2.set key.of { D.holder key.of with runs := (D.holder key.of).runs ++ [(D.1.s.runs.length + 1, x)] }) := by
  set D' : Duo G := (_, D.2.set _ _)
  have c := F.counts
  dsimp only at c
  have has := F.takes tk hl
  have g : D.Grows D' := grows_set rfl has.lt ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  refine F.of_start g rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun of lt _ _ _ => ?_) (mus_set rfl has.lt rfl) ?_
    (fun k' hk => ?_) ⟨has.lt.trans_le g.len, ((g.key _ has.lt).1.trans (F.cls has)).trans cls.symm,
      Option.isSome_iff_exists.2 ⟨h, hl⟩, nofun, nofun, ?_⟩ (fun j t g => ?_) (fun j => ?_) (fun j e => ?_) nofun
  · rw [holder_set rfl has.lt]
    split_ifs with e
    · rw [e]
    · rfl
  · show (D.2.set _ _).length = D.1.s.made ∧ (D.1.s.runs ++ [_]).length = D.1.s.made + D.1.s.batches + (D.1.s.reshares + 1) ∧
      D.1.s.made ≤ _ ∧ D.1.s.batches ≤ _ ∧ D.1.s.reshares + 1 ≤ _ ∧ D.1.s.met ≤ _
    simp only [List.length_append, List.length_singleton, List.length_set]; omega
  · rw [show D'.1.s.runs.length = D.1.s.runs.length + 1 from List.length_append, show D'.1.s.reshares = D.1.s.reshares + 1 from rfl,
      show D'.1.s.batches = D.1.s.batches from rfl, show D'.1.s.met = D.1.s.met from rfl]
    rcases List.mem_or_eq_of_mem_set hk with hk | rfl
    · obtain ⟨y1, y2, y3, y4, y5, y6⟩ := F.keys k' hk
      exact ⟨y1, y2, fun x hx => (y3 x hx).trans (by omega), by omega, fun x hx => (y5 x hx).trans_le (by omega), y6⟩
    · obtain ⟨y1, y2, y3, y4, y5, y6⟩ := F.keys _ (holder_mem has.lt)
      refine ⟨y1, y2, fun x hx => ?_, by simp; omega, fun x hx => (y5 x hx).trans_le (by omega), y6⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact (y3 x hx).trans (by omega)
      · rw [List.mem_singleton.1 hx]
  · rintro _ _ _ _ ⟨⟩
    exact ⟨has.grows g, tk.1, ne⟩
  · beta_reduce; split_ifs <;> simp [PartyRun.Shaped]
  · beta_reduce; split_ifs <;> simp [Stage.First]
  · have := mem_sdiff.1 (lead_mem (P := P) e)
    simp [this.1, this.2]

theorem Duo.Facts.batched (F : D.Facts O) {P key π π' own three notes} {t : Told} {bs : List (ℕ × (Fin 4 → Moulin.Proof.Box.Attempt))}
    (hl : lead P = some h) (cap : D.1.s.batches < G.B) (tk : D.1.s.Takes P key) (few : bs.length ≤ 8)
    (new : ∀ x ∈ bs, 8 * D.1.s.runs.length ≤ x.1 ∧ x.1 < 8 * D.1.s.runs.length + 8 ∧ ∀ i, (x.2 i).stage = .made)
    (tries : ∀ i, ∀ y ∈ (own h).attempts i, (bs.lookup (blockNo D.1.s.runs.length i)).isSome ∧ (notes i).tie = y.test.tie ∧
      Untie y.cover) :
    Duo.Facts O ({ D.1 with
        s := (D.1.s.addBatch P key (O (.a key.rho)) π π' own three).2, told := update D.1.told D.1.s.runs.length t
        notes := update D.1.notes D.1.s.runs.length notes },
      D.2.set key.of { D.holder key.of with
        tries := { (D.holder key.of).tries with blocks := (D.holder key.of).tries.blocks ++ bs } }) := by
  set D' : Duo G := (_, D.2.set _ _)
  have c := F.counts
  dsimp only at c
  have has := F.takes tk hl
  have g : D.Grows D' := grows_set rfl has.lt ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := F.keys _ (holder_mem has.lt)
  refine F.of_start g rfl rfl rfl rfl rfl (fun _ lt => update_of_ne lt.ne ..) (fun of lt r lr i => ?_) (mus_set rfl has.lt rfl) ?_
    (fun k' hk => ?_) ⟨has.lt.trans_le g.len, (g.key _ has.lt).1.trans (F.cls has),
      Option.isSome_iff_exists.2 ⟨h, hl⟩, nofun, ?_, nofun⟩ (fun j t g => ?_) (fun j => ?_) (fun j e => ?_) ?_
  · rw [holder_set rfl has.lt]
    split_ifs with e
    · have := i.1.2
      simp only [Attempts.get, List.lookup_append, e]
      rw [lookup_none (x := bs) fun y hy => by have := new y hy; unfold blockNo; omega, Option.or_none]
    · rfl
  · show (D.2.set _ _).length = D.1.s.made ∧ (D.1.s.runs ++ [_]).length = D.1.s.made + (D.1.s.batches + 1) + D.1.s.reshares ∧
      D.1.s.made ≤ _ ∧ D.1.s.batches + 1 ≤ _ ∧ D.1.s.reshares ≤ _ ∧ D.1.s.met ≤ _
    simp only [List.length_append, List.length_singleton, List.length_set]; omega
  · rw [show D'.1.s.runs.length = D.1.s.runs.length + 1 from List.length_append, show D'.1.s.reshares = D.1.s.reshares from rfl,
      show D'.1.s.batches = D.1.s.batches + 1 from rfl, show D'.1.s.met = D.1.s.met from rfl]
    rcases List.mem_or_eq_of_mem_set hk with hk | rfl
    · obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := F.keys k' hk
      exact ⟨y1, y2, fun x hx => (y3 x hx).trans (by omega), y4, fun x hx => (y5 x hx).trans_le (by omega), by omega, y7⟩
    · refine ⟨z1, z2, fun x hx => (z3 x hx).trans (by omega), z4, fun x hx => ?_, by simp; omega, z7⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact (z5 x hx).trans_le (by omega)
      · have := new x hx; omega
  · rintro _ _ ⟨⟩
    exact has.grows g
  · beta_reduce; split_ifs <;> simp [PartyRun.Shaped]
  · beta_reduce; split_ifs <;> simp [Stage.First]
  · beta_reduce; split_ifs <;> simp
  · rintro _ _ j ⟨⟩ e p hp
    cases e.symm.trans hl
    have hh := mem_sdiff.1 (lead_mem hl)
    simp only [if_neg hh.2, if_pos hh.1] at hp
    cases hp
    refine ⟨rfl, fun i t ht => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨y1, y2, y3⟩ := tries i y hy
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 y1
    refine ⟨⟨τ i.2, ?_, (new _ (mem_lookup hτ)).2.2 _⟩, (congrArg (fun n : Tn → Note => (n i).tie)
      (update_self _ notes D.1.notes)).trans y2, y3,
      fun a ha e => absurd e (F.wave_lt ha).ne⟩
    rw [holder_set rfl has.lt, if_pos rfl]
    simp only [Attempts.get, List.lookup_append, hτ]
    rw [lookup_none fun y hy => by have := z5 y hy; unfold blockNo; omega]
    rfl
end MoulinUnaided.Box
