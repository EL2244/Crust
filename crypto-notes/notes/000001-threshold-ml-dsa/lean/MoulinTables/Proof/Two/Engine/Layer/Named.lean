import MoulinTables.Proof.Two.Engine.Layer.Real

/-! # Named values and pads under the keys toward corrupt parties -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open Late (bareOf garbled streamsOf padded)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (ν : Shares → PMF Pair)
variable (g : (z : A L) → AV L z) (N : ℕ) (key : Key)

/-- The answers from the tables. -/
def tables : Wants L ν where
  own l := (scheme L ν).pick l.1 (g ((scheme L ν).table l.1)) l.2
  draw n j v := (ν v).map (·, (gT g (.keys n) j).2.2.2)
/-- The keys toward corrupt parties. -/
def mask (k : L.Rings) : L.Rings := fun j => (k j).map fun r l => if l ∈ C then r l else none
theorem mask_at (k : L.Rings) (j l) : (mask k).at j l = if l ∈ C then k.at j l else none := by
  simp only [Layers.Rings.at, mask]; cases k j <;> simp
theorem mask_update (κ κ₀ : (F.setting C C').KeyName → L.Secret) (k : L.Rings) (j r) :
    mask (update k j (some (fill κ₀ j r))) = update (mask k) j (some fun l => if l ∈ C then fill κ j r l else none) := by
  funext l
  by_cases e : l = j
  · subst e; simp only [mask, update_self, Option.map_some]
    exact congrArg some (funext fun i => if_ctx_congr Iff.rfl (fun c => by simp only [fill, if_neg fun b : Both C l i => b.2.1 c]) fun _ => rfl)
  · simp only [mask, update_of_ne e]
theorem gather_add {R : Rings p} (j : p.Party) (l : Label p) (x y : Finset p.Party → l.Msg R) :
    l.gather j (fun O => x O + y O) = l.gather j x + l.gather j y := by
  cases l with
  | commit a =>
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun t => funext fun o => ?_)) <;>
      simp only [Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
  | list l => rfl
  | step v =>
    refine Prod.ext (funext fun o => ?_) (funext fun i => ?_) <;> simp only [Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs
    · rfl
    · simp
    · refine Prod.ext rfl (funext fun o => ?_)
      simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
    · simp
/-- The pads under the keys toward corrupt parties, on a message. -/
def topped (k : L.Ring) (j : p.Party) : Option (Message F.R) → Option (Message F.R)
  | some ⟨l, u⟩ => some ⟨l, u + (l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (padV g (k i) j l i), 0)⟩
  | none => none
theorem pads_eq {j : p.Party} (hj : j ∉ C) (k : L.Rings) (l : Label p) (t : Finset p.Party → l.Msg F.R) :
    (l.gather j fun O => t O + ∑ i ∈ O.erase j, signed j i (padW g (tables ν g) (k.at j) j l i)) =
      padded C (gT g) j l t + l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (padV g ((mask k).at j i) j l i) := by
  rw [padded, ← gather_add]
  refine congrArg _ (funext fun O => ?_)
  have e : O.erase j = (O \ C).erase j ∪ (O ∩ C).erase j := by rw [← erase_union_distrib, sdiff_union_inter]
  rw [e, sum_union ((disjoint_sdiff_inter O C).mono (erase_subset ..) (erase_subset ..)), add_assoc]
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_))
  · rw [padW, dif_pos ⟨hj, (mem_sdiff.1 (mem_of_mem_erase hi)).2, (ne_of_mem_erase hi).symm⟩]; rfl
  · have c := (mem_inter.1 (mem_of_mem_erase hi)).2
    rw [padW, dif_neg fun b => b.2.1 c, mask_at, if_pos c]
/-- The values `ρ` between `j` and the corrupt parties are those under its keys. -/
def Under (r : L.Ring) (j : p.Party) (n : Name) (ρ : Pairs F.R) : Prop := ∀ l ∈ C, ρ j l = partV g (r l) n j l ∧ ρ l j = partV g (r l) n l j
section Rho
variable {g} {m : Mine F.R} {j : p.Party} {n : Name} {r : L.Ring} {φ : Name → Pairs F.R} (hj : j ∉ C) (h : Under g r j n (φ n)) (o : Wire.Own F.R)
include hj h
theorem rho_eq {i l : p.Party} (e : i = j ∨ l = j) (b) :
    m.rho ∅ (fun i => (spread j (fun l => partW g (tables ν g) (r l) n j l) (fun i => partW g (tables ν g) (r i) n i j) i, o)) n i l b =
      Mine.rho C { m with pair := φ } (fun i => (gT g (.keys n) i).2.2) n i l b := by
  unfold Mine.rho
  by_cases d : i = l
  · rw [if_pos d, if_pos d]; rfl
  rw [if_neg d, if_neg d, if_neg (by simp)]
  rcases e with rfl | rfl
  · simp only [spread, if_true, partW]
    by_cases c : l ∈ C
    · rw [dif_neg fun b => b.2.1 c, if_pos (.inr c), ← (h l c).1]
    · rw [dif_pos ⟨hj, c, d⟩, if_neg (by simp [hj, c])]; rfl
  · simp only [spread, if_neg d, if_true, partW]
    by_cases c : i ∈ C
    · rw [dif_neg fun b => b.1 c, if_pos (.inl c), ← (h i c).2]
    · rw [dif_pos ⟨c, hj, d⟩, if_neg (by simp [hj, c])]; rfl
end Rho

/-- The memory with other named values. -/
def repair (s : F.Home) (π : F.Dg → Option (F.Index → Pairs F.R)) (φ : p.Party → Name → Pairs F.R) : F.Home :=
  { s with pairs := π, mine := fun j => { s.mine j with pair := φ j } }
/-- The message on tables, as `Mine.send` gives it. -/
def sendI (m : Mine F.R) (j : p.Party) (chals : List MoulinCores.Chal) (t : Aside F.R) (A : Mat) (y : Pair) (l : Label p) : l.Msg F.R × Bare F.R :=
  (padded C (gT g) j l (m.term j chals A y l), bareV g C m j chals t l) + streamsOf (gT g) j (t j).2.2.2 (fun v i => m.chain v i) l
theorem send_eq {j : p.Party} (hj : j ∉ C) (k : L.Rings) (m : Mine F.R) (φ chals t t' A y l) (o : (t j).2 = (t' j).2)
    (e : bareV g ∅ m j chals t l = bareV g C { m with pair := φ } j chals t' l) :
    topped g ((mask k).at j) j (some ⟨l, sendI (C := C) g { m with pair := φ } j chals t' A y l⟩) =
      some ⟨l, sendV g m j chals t A y l (padW g (tables ν g) (k.at j) j l)⟩ := by
  have a : Mine.term { m with pair := φ } j chals A y l = m.term j chals A y l := by cases l <;> rfl
  rw [topped, sendV, sendI, pads_eq ν g hj, e, a, o]
  refine congrArg (fun u => some (⟨l, u⟩ : Message F.R)) (Prod.ext ?_ ?_)
  · exact add_right_comm ..
  · exact add_zero _
theorem commit_eq {s : F.Home} {k : L.Rings} {π φ j n} (hj : j ∉ C) (w : Under g (k.at j) j n (φ j n)) (y : Pair) :
    let t : Aside F.R := fun i => (gT g (.keys n) i).2.2; let m := (repair s π φ).mine j
    let r := commitV g key s j n (spread j (fun l => partW g (tables ν g) (k.at j l) n j l) fun i => partW g (tables ν g) (k.at j i) n i j)
      (padW g (tables ν g) (k.at j) j _) (y, (gT g (.keys n) j).2.2.2)
    r.1 = topped g ((mask k).at j) j (some ⟨.commit n, sendI (C := C) g m j [] t key.1.2 y (.commit n)⟩) ∧
      committed (repair s π φ) j n (m.bunch C j t n) = repair r.2 π φ := by
  intro t m r
  let t' : Aside F.R := fun i => (spread j (fun l => partW g (tables ν g) (k.at j l) n j l) (fun i => partW g (tables ν g) (k.at j i) n i j) i,
    (gT g (.keys n) j).2.2.2)
  refine ⟨(send_eq ν g hj k (s.mine j) (φ j) [] t' t key.1.2 y (.commit n) rfl ?_).symm, ?_⟩
  · have e : (fun b l => (s.mine j).rho ∅ t' n j l b) = fun b l => m.rho C t n j l b := funext fun b => funext fun l => rho_eq ν hj w _ (.inl rfl) b
    simp only [bareV, Late.bareOf, e]; rfl
  · have e : m.bunch C j t n = (s.mine j).bunch ∅ j t' n := funext fun b => funext fun i => if_congr Iff.rfl (rho_eq ν hj w _ (.inr rfl) b).symm rfl
    rw [e]
    simp only [r, commitV, committed, repair]
    congr 1
    funext l
    by_cases d : l = j
    · subst d; simp only [update_self]; rfl
    · simp only [update_of_ne d]
theorem name_inj {r r' : F.Dg} {a a' : F.Index} (e : F.name r a = F.name r' a') : r = r' ∧ a = a' := by
  have m := congrArg (· % F.most) e
  simp only [Frame.name, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at m
  simp only [Frame.name, m, Nat.add_right_cancel_iff] at e
  exact ⟨(Fintype.equivFin _).injective (Fin.ext (Nat.eq_of_mul_eq_mul_right a.pos e)), Fin.ext m⟩
/-- The named values are those under the keys of honest preparers. -/
def Fits (s : F.Home) (k : L.Rings) (D : Set p.Party) (π : F.Dg → Option (F.Index → Pairs F.R)) (φ : p.Party → Name → Pairs F.R) : Prop :=
  (∀ rid ρ, π rid = some ρ → ↑(S p C) ⊆ D ∧ ∀ i, ∀ j ∈ S p C, Under g (k.at j) j (F.name rid i) (ρ i)) ∧
  ∀ j n, s.desk.book.mark j (.attempt n) ≠ none → Under g (k.at j) j n (φ j n)
variable {g} {s : F.Home} {k : L.Rings} {D : Set p.Party} {π φ}
theorem Fits.fades (h : Fits g s k D π φ) {s' : F.Home} (f : ∀ j n, s'.desk.book.mark j (.attempt n) ≠ none → s.desk.book.mark j (.attempt n) ≠ none) :
    Fits g s' k D π φ := ⟨h.1, fun j n e => h.2 j n (f j n e)⟩
theorem Fits.grow (h : Fits g s k D π φ) (j) : Fits g s k (insert j D) π φ :=
  ⟨fun rid ρ e => ⟨(h.1 rid ρ e).1.trans (Set.subset_insert ..), (h.1 rid ρ e).2⟩, h.2⟩
theorem Fits.read (h : Fits g s k D π φ) (i : Inv s k D) {j} (e : k j = none) (r) : Fits g s (update k j r) D π φ := by
  have same {l} (m : l ∈ S p C) (c : ↑(S p C) ⊆ D) : Layers.Rings.at (update k j r) l = k.at l := by
    rw [Layers.Rings.at, update_of_ne fun d : l = j => i.2 l (c (mem_coe.2 m)) (d ▸ e)]; rfl
  exact ⟨fun rid ρ e => ⟨(h.1 rid ρ e).1, fun a l m => same m (h.1 rid ρ e).1 ▸ (h.1 rid ρ e).2 a l m⟩,
    fun l n e => have b := i.1 l (.inl ⟨_, e⟩); same b.1 b.2 ▸ h.2 l n e⟩
/-- The values that the translator names. -/
def namedV (g : (z : A L) → AV L z) (k : L.Rings) (rid : F.Dg) : F.Index → Pairs F.R := fun a i l =>
  let ρ (j : p.Party) := spread j (fun l => partV g (k.at j l) (F.name rid a) j l) fun i => partV g (k.at j i) (F.name rid a) i j
  if i ∈ C then ρ l i l else ρ i i l
theorem under_named (rid a) {j} (m : j ∈ S p C) : Under g (k.at j) j (F.name rid a) (namedV g (mask k) rid a) := fun l c => by
  have hj := (mem_sdiff.1 m).2
  simp only [namedV, if_neg hj, if_pos c, spread, if_true, if_neg fun d : l = j => hj (d ▸ c), mask_at, and_self]
theorem Fits.took (h : Fits g s k D π φ) (iv : Inv s k D) (e : ↑(S p C) ⊆ D) (j r) (out : (F.setting C C').Result) (ρ) :
    ∃ π' φ', took (C := C) (C' := C') N (repair s π φ) j r out (namedV g (mask k) r.1) = repair (took N s j r out ρ) π' φ' ∧
      Fits g (took (C := C) (C' := C') N s j r out ρ) k D π' φ' := by
  let ρ' := (π r.1).getD (namedV g (mask k) r.1)
  have good (i) (l) (m : l ∈ S p C) : Under g (k.at l) l (F.name r.1 i) (ρ' i) := by
    simp only [ρ']
    rcases d : π r.1 with _ | x
    exacts [under_named r.1 i m, (h.1 _ _ d).2 i l m]
  refine ⟨update π r.1 (some ρ'), update φ j (learn { s.mine j with pair := φ j } r.1 out ρ').pair, ?_, fun rid x d => ⟨e, ?_⟩, fun l n b => ?_⟩
  · simp only [Keying.took, repair]
    congr 1
    funext l
    by_cases d : l = j
    · subst d; simp only [update_self]; rfl
    · simp only [update_of_ne d]
  · by_cases c : rid = r.1
    · subst c; rw [update_self] at d; cases d; exact good
    · rw [update_of_ne c] at d; exact (h.1 rid x d).2
  · have m := holds (C := C) (D := C'.1) (N := N) j (r.2.items r.1) s.desk.book
    have inv : l ∈ S p C ∨ s.desk.book.mark l (.attempt n) ≠ none := (m.2 l _ b).elim .inr fun x => .inl (x.1 ▸ x.2.1)
    by_cases d : l = j
    swap
    · rw [update_of_ne d]; exact h.2 l n ((m.2 l _ b).resolve_right fun x => d x.1)
    subst d
    rw [update_self]
    show Under g _ l n (if c : ∃ a, n = F.name r.1 a then ρ' c.choose else φ l n)
    split_ifs with c
    · by_cases q : l ∈ S p C
      · have := good c.choose l q; rwa [← c.choose_spec] at this
      · exact (q (inv.elim id fun x => (iv.1 l (.inl ⟨_, x⟩)).1)).elim
    · refine h.2 l n ((m.2 l _ b).resolve_right fun x => c ?_)
      obtain ⟨i, -, y⟩ := List.mem_flatMap.1 x.2.2
      rcases List.mem_append.1 y with y | y <;> split_ifs at y <;> simp_all

end MoulinTables.Two.Run.Keying
