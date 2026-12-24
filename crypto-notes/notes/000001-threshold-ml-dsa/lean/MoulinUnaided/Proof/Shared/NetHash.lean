import MoulinUnaided.Proof.Shared.NetLawful
import MoulinUnaided.Proof.Shared.NetShape
import MoulinUnaided.Proof.Whole.Channels.LateNetHash
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ}
section
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b : Book G It} {v v' : View G It}

theorem clean_step (hG : G.Ok) (hA : A.Ok) (hS : Splits A B) (hO : S.Ok B) {b b' : DigestLayer.Book G It} {l} (hs : b.Sound A nb B) (hc : b.Clean A B) (hs' : b'.Sound A nb B)
    (h : Shaped A S B b' l) (e : b'.runs = b.runs) (ha : A.Apart (b'.hashed A B)) (hn : ¬ b'.Nonced) : b'.Clean A B := by
  have one : ∀ a ∈ b'.held, ∀ a' ∈ b'.held, a.chain A B = a'.chain A B → a.Same a' := fun a h1 a' h2 e' => by
    obtain ⟨c, h3, y, h4, h5⟩ := (h.held a h1).run
    obtain ⟨c', h3', y', h4', h5'⟩ := (h.held a' h2).run
    obtain ⟨z, hz, ns, e1, -⟩ := hs'.rid c _ h3
    obtain ⟨z', hz', ns', e2, -⟩ := hs'.rid c' _ h3'
    cases h4.symm.trans hz; cases h4'.symm.trans hz'
    have := task_eq hG hs hc.2 (e ▸ List.mem_of_getElem? h4) (e ▸ List.mem_of_getElem? h4')
      (Prod.mk.inj (e1.symm.trans ((congrArg Prod.fst e').trans e2))).1
    exact same_of_chain hS hO ha hn (h.held a h1) (h.held a' h2) (h5.trans (this.trans h5'.symm))
      ((hs'.runs y (List.mem_of_getElem? h4)).2.2.imp fun _ h => (congrArg Prod.fst e1).trans (h.1.trans (by rw [h5])))
      (fun _ h => List.mem_flatMap.2 ⟨a, h1, List.mem_append_right _ h⟩) (fun _ h => List.mem_flatMap.2 ⟨a', h2, List.mem_append_right _ h⟩) e'
  refine ⟨one, fun y hy z hz e' => ?_⟩
  obtain ⟨h1, r, g, h2, h3, h4⟩ := h.names y hy
  obtain ⟨h1', r', g', h2', h3', h4'⟩ := h.names z hz
  have e1 := digest_inj hA ha (fun _ h => List.mem_flatMap.2 ⟨_, h1, List.mem_append_left _ h⟩)
    (fun _ h => List.mem_flatMap.2 ⟨_, h1', List.mem_append_left _ h⟩) e'
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 h2'
  have := List.nodup_iff_injective_getElem.1 hs'.apart (a₁ := ⟨r, by simpa using l⟩) (a₂ := ⟨r', by simpa using l'⟩)
    (by simp only [List.getElem_map, h3, h3']; exact congrArg Prod.fst e1)
  rw [h4, h4', wrote, wrote, (one _ h1 _ h1' e1).2, show y.2.2.rid = z.2.2.rid from congrArg Prod.fst e1, Fin.mk.inj this]
theorem note_runs {o N x off y} (hd : b.1.deed A B nb v off (Turn.bare x) = some y) (sh : Shifts v.digs v'.digs y) :
    v.runs.length < v'.runs.length ∧ (∃ j t name, x = .start j t name ∧ b.1.runs.length < nb ∧ note A B S b v v' o N x =
      (.started, { b.1 with runs := b.1.runs ++ [⟨j, t, named B t name, N⟩] }, b.2)) ∨
    ¬ v.runs.length < v'.runs.length ∧ (note A B S b v v' o N x).2.1.runs = b.1.runs := by
  have old := DigestLayer.note_runs (o := o) (N := N) hd sh
  rcases note_cases (A := A) (S := S) (b := b) (v := v) (v' := v') o N x with e | h
  · rw [e]
    refine old.imp (fun ⟨h, j, t, name, e, hl, e'⟩ => ⟨h, j, t, name, ?_, hl, by rw [e']; rfl⟩) fun h => ⟨h.1, h.2.1⟩
    cases x <;> cases e; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, e, -, -, -, hx⟩ := h.echoes hd
  exact .inr ⟨(old.resolve_left fun ⟨_, _, _, _, e, _⟩ => hx _ _ _ e).1, congrArg (·.2.runs) e⟩
theorem note_nonced {o N x off y} (hd : b.1.deed A B nb v off (Turn.bare x) = some y) (e : (note A B S b v v' o N x).2.1.runs = b.1.runs)
    (hn : (note A B S b v v' o N x).2.1.Nonced) : b.1.Nonced := by
  rcases note_cases (A := A) (S := S) (b := b) (v := v) (v' := v') o N x with e' | h
  · rw [e'] at e hn; exact (noting ..).nonced e hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, e', -⟩ := h.echoes hd
  rwa [show (note A B S b v v' o N x).2.1 = _ from congrArg Prod.snd e'] at hn
theorem note_shaped {o N x off y} (hs : b.1.Sound A nb B) (h : Shaped A S B b.1 v.digs) (hd : b.1.deed A B nb v off (Turn.bare x) = some y)
    (sh : Shifts v.digs v'.digs y) : Shaped A S B (note A B S b v v' o N x).2.1 v'.digs := by
  rcases note_cases (A := A) (S := S) (b := b) (v := v) (v' := v') o N x with e | h'
  swap; · exact h'.shaped hs h hd sh
  have nr := DigestLayer.note_runs (o := o) (N := N) hd sh
  rw [e]
  exact shaped_old hs h hd sh (fun h => (nr.resolve_right fun h' => h'.1 h).2.imp fun _ ⟨t, n, e, _, e'⟩ => ⟨t, n, e, congrArg (·.2.runs) e'⟩)
    (fun h => (nr.resolve_left fun h' => h h'.1).2.1) (noting ..)
end
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop}
variable (A S nb B Good view Has) in
structure Kept (z : (Book G It × Λ.σ) × Tab Λ.V) : Prop where
  fine : Fine A nb B Good Has z.1.1.1 z.1.2
  shaped : Shaped A S B z.1.1.1 (view z.1.2).digs
  clean : A.Apart (z.1.1.1.hashed A B) → ¬ z.1.1.1.Nonced → z.1.1.1.Clean A B
variable (hG : G.Ok) (hA : A.Ok) (hS : Splits A B) (hO : S.Ok B) (hB : B.Lawful Λ Good view Has) (last)
include hG hA hS hO hB in
theorem Kept.step {z} (hz : Kept A S nb B Good view Has z) (x) : ∀ r ∈ ((atop A S nb Λ B last).law x z).support, Kept A S nb B Good view Has r.2 := by
  intro r hr
  have same (e : r.2.1 = z.1) : Kept A S nb B Good view Has r.2 := ⟨e ▸ hz.fine, e ▸ hz.shaped, e ▸ hz.clean⟩
  cases x with
  | book => rw [law_book hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact hz
  | free x => exact same (law_free hB last x z r hr)
  | pass x off =>
    rw [law_pass hB] at hr
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, ho, N, rfl⟩; · exact hz
    have le := note_le (A := A) (S := S) (b := z.1.1) (v := view z.1.2) (v' := view o.2.1) o.1 N x
    have sh := (hB.keeps y _ hz.fine.good o ho).2.1
    have fine := fine_step (S := S) (N := N) hB hz.fine hd ho
    have nr := note_runs (S := S) (o := o.1) (N := N) hd sh
    have shaped := note_shaped (o := o.1) (N := N) hz.fine.sound hz.shaped hd sh
    refine ⟨fine, shaped, fun h1 h2 => ?_⟩
    have hc := hz.clean (h1.mono (hashed_mono le)) (mt (nonced_mono le) h2)
    rcases nr with ⟨-, _, _, _, -, -, e⟩ | ⟨-, e⟩
    · simp only [e]; exact hc
    · exact clean_step hG hA hS hO hz.fine.sound hc fine.sound shaped e h1 h2
variable (A S nb B Good view Has) in
def left (z : (Book G It × Λ.σ) × Tab Λ.V) : ℝ≥0∞ := if Kept A S nb B Good view Has z then
  if z.1.1.1.Nonced then 1 else (nb ^ 2 - z.1.1.1.runs.length ^ 2 : ℕ) / 2 ^ 512 else ⊤
include hG hA hS hO hB in
theorem left_falls (x z) : avg ((atop A S nb Λ B last).law x z) (fun r => left A S nb B Good view Has r.2) ≤ left A S nb B Good view Has z := by
  by_cases hz : Kept A S nb B Good view Has z
  swap; · rw [left, if_neg hz]; exact le_top
  have bound (c : ℝ≥0∞) (h : ∀ r ∈ ((atop A S nb Λ B last).law x z).support, left A S nb B Good view Has r.2 ≤ c) :=
    (avg_le_avg h).trans (avg_const _ c).le
  have same (r) (hr : r ∈ ((atop A S nb Λ B last).law x z).support) (e : r.2.1 = z.1) :
      left A S nb B Good view Has r.2 ≤ left A S nb B Good view Has z := by
    rw [left, left, if_pos hz, if_pos (hz.step hG hA hS hO hB last x r hr), e]
  by_cases hn : z.1.1.1.Nonced
  · refine bound _ fun r hr => ?_
    rw [left, left, if_pos hz, if_pos (hz.step hG hA hS hO hB last x r hr), if_pos hn, if_pos (nonced_mono (lost_stays hB last x z r hr) hn)]
  cases x with
  | book => exact bound _ fun r hr => same r hr (by rw [law_book hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl)
  | free x => exact bound _ fun r hr => same r hr (law_free hB last x z r hr)
  | pass x off =>
    have st := hz.step hG hA hS hO hB last (.pass x off)
    rw [law_pass hB, passing] at st ⊢
    rcases hd : z.1.1.1.deed A B nb (view z.1.2) off x.bare with _ | y <;> rw [hd] at st
    · exact (avg_pure _ _).le
    rw [Option.elim_some, Tool.Hyb.avg_bind'] at *
    refine (avg_le_avg fun o ho => ?_).trans (avg_const _ _).le
    replace st (N) := st _ ((PMF.mem_support_bind_iff _ _ _).2 ⟨o, ho, (PMF.mem_support_map_iff _ _ _).2 ⟨N, PMF.mem_support_uniformOfFintype N, rfl⟩⟩)
    rw [Tool.Hyb.avg_map, left, if_pos hz, if_neg hn]
    have nr (N) := note_runs (S := S) (o := o.1) (N := N) hd (hB.keeps y _ hz.fine.good o ho).2.1
    by_cases hg : (view z.1.2).runs.length < (view o.2.1).runs.length
    · obtain ⟨j, t, name, rfl, hl, -⟩ := ((nr 0).resolve_right fun h => h.1 hg).2
      let bad := (z.1.1.1.runs.map (·.nonce)) ++ (z.1.1.1.listed.filter (·.1 = j)).map (·.2)
      have len : bad.length ≤ 2 * z.1.1.1.runs.length := by
        have := (hz.shaped.listed j).trans ((card_filter_le _ _).trans (card_range _).le)
        simp only [bad, List.length_append, List.length_map]; omega
      refine le_trans (b := avg (unif Piece) fun N => indB (N ∈ bad) +
        ((nb ^ 2 - (z.1.1.1.runs.length + 1) ^ 2 : ℕ) / 2 ^ 512 : ℝ≥0∞)) (Tool.Hyb.avg_mono _ fun N => ?_) ?_
      · rw [left, if_pos (st N)]
        simp only [note, Turn.bare, Book.note, Prod.map_apply, if_pos hg, List.length_append, List.length_singleton]
        split_ifs with h
        · refine le_add_right (le_of_eq (if_pos (decide_eq_true (by_contra fun hb => hn ?_))).symm)
          simp only [bad, List.mem_append, List.mem_map, List.mem_filter, not_or, not_exists, not_and] at hb
          refine h.imp (mt fun h' => ?_) fun ⟨y, h1, h2⟩ => (List.mem_append.1 h1).elim (fun h1 => ⟨y, h1, h2⟩) fun h1 => ?_
          · simpa [List.nodup_append, h'] using fun y hy _ e => hb.1 y hy e
          · cases List.mem_singleton.1 h1; exact (hb.2 _ ⟨h2, by simp⟩ rfl).elim
        · exact le_add_self
      · rw [Tool.Hyb.avg_add, avg_const]
        refine (add_le_add (avg_mem bad) le_rfl).trans ?_
        rw [ENNReal.div_add_div_same, ← Nat.cast_add]
        gcongr
        have : (z.1.1.1.runs.length + 1) ^ 2 ≤ nb ^ 2 := Nat.pow_le_pow_left hl 2
        rw [add_sq] at *; omega
    · refine (Tool.Hyb.avg_mono _ fun N => ?_).trans (avg_const _ _).le
      have e := ((nr N).resolve_left fun h => hg h.1).2
      rw [left, if_pos (st N), if_neg fun h => hn (note_nonced hd e h), e]
end MoulinUnaided.Whole.DigestLayer.Seeded
