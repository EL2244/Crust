import MoulinHelped.Proof.LinkFindRowAll
import MoulinHelped.Proof.LinkFindSoftRow
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Linking.Soft
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.ByteBlame.Finding MoulinHelped.ByteBlame.Road MoulinHelped.Linking.Keep
open Moulin.Engine (nth)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {N : ℕ} (g : Fix') (θ : Finding.Bound G)

def num (i : Party G) : Fin 129 := .ofNat 129 (G.point i)
def seatAt {β : Type} (r : Fin 129) (f : Party G → β) (b : β) : β := if h : ∃ i ∈ θ.t.rounders, num i = r then f h.choose else b
def lowOf (N : ℕ) (e : Dig ⊕ ℕ) : Dig ⊕ Fin N := e.elim .inl fun c => if h : c < N then .inr ⟨c, h⟩ else .inl default
def keyOf (N : ℕ) : Choice N := ((.ofNat 33 θ.t.audits, .ofNat 65 θ.t.candidates), .ofNat 64 θ.t.f, θ.t.rounders.image num, (θ.t.rounders ∩ G.corrupt).image num, θ.rid,
  fun s => seatAt θ s.1 (fun i => lowOf N (θ.src i s.2)) (.inl default), fun s => seatAt θ s.1 (θ.X · s.2) 0)
def auditAt (x : Dig × Dig) : Stream := audits g (encode [List.ofFn x.1, List.ofFn x.2])
def ditherAt (nu : Dig) (s : Spot' N) : Stream :=
  cellAt g (s.1.map id (·.val)) "dither" [List.ofFn s.2.1, List.ofFn nu, le 2 s.2.2.1.1, le 2 s.2.2.1.2, le 2 s.2.2.2]
variable {θ} (ok : G.Ok) (fit : θ.Fit N)
include ok
theorem num_val (i : Party G) : (num i).val = G.point i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ok.1 i).2)
include fit
theorem num_inj : Set.InjOn (num (G := G)) θ.t.rounders := fun i a j b e => by
  have sub (i) (m : i ∈ θ.t.rounders) : i ∈ G.members θ.t.committee :=
    fit.1.1.1 (θ.t.holders_subset ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 m))))
  exact (ok.2 θ.t.committee).1.injOn (sub i a) (sub j b) (by rw [← num_val ok, ← num_val ok, e])

theorem seat_num {β : Type} {i} (m : i ∈ θ.t.rounders) (f : Party G → β) (b) : seatAt θ (num i) f b = f i := by
  have h : ∃ j ∈ θ.t.rounders, num j = num i := ⟨i, m, rfl⟩
  rw [seatAt, dif_pos h, num_inj ok fit h.choose_spec.1 m h.choose_spec.2]
theorem past_ev (nu dr : Dig) (H : Slot × Fin 8 → Stream) (d : Party G → ℕ → Pair)
    (hd : ∀ i ∈ θ.t.rounders, ∀ c : Fin 64, d i c = ditherOf θ.t.roundingRow (nth fun j => H ((num i, c), j)))
    (h : θ.Past g (List.ofFn nu) (List.ofFn dr) d) : Ev (keyOf θ N) (auditAt g (θ.rid, dr)) (ditherAt g nu) H := by
  obtain ⟨S, key, K, e⟩ := fit.1.form
  have K32 : 4 ≤ θ.t.attempts ∧ θ.t.attempts ≤ 32 := by have := fit.1.1; rw [e] at this ⊢; exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
  have sz : θ.t.audits ≤ 32 ∧ θ.t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split_ifs <;> omega
  have k1 : counts (keyOf θ N) = (θ.t.audits, θ.t.candidates) := Prod.ext (Nat.mod_eq_of_lt (by omega)) (Nat.mod_eq_of_lt (by omega))
  have row : rowOf (keyOf θ N).2.1 = θ.t.roundingRow := by
    have f := Round.f_range ok fit.1.1
    have v : ((keyOf θ N).2.1 : ℕ) = θ.t.f := Nat.mod_eq_of_lt f.2
    rw [rowOf, if_neg fun u => by rw [u] at v; have : θ.t.f = 0 := v.symm; omega, v, Task.narrow_eq ok fit.1.1]
  have nb (i) : θ.t.number i = (num i).val := by rw [num_val ok, Task.number, if_neg (by rw [e]; simp [Task.receivers])]
  set a := auditAt g (θ.rid, dr)
  obtain ⟨sub, card⟩ := Byte.audit_count' a (Nat.le_add_left θ.t.audits θ.t.attempts) 0
  have lt (n) : cand (θ.t.audits, θ.t.candidates) a n < 64 := by
    rw [cand, List.getD_eq_getElem?_getD]
    rcases u : ((audited a θ.t.audits (List.range θ.t.candidates) 0).1.sort (· ≤ ·))[n / 2816]? with _ | c
    · simp
    · have : c < θ.t.candidates := mem_range.1 (sub ((mem_sort _).1 (List.mem_of_getElem? u))); simp only [Option.getD_some]; omega
  obtain ⟨n, n40, h⟩ := h
  refine ⟨⟨n, n40⟩, ?_⟩
  have inj : Set.InjOn (place (θ.t.audits, θ.t.candidates) a) (bits (θ.t.audits, θ.t.candidates) a n ×ˢ θ.t.rounders.image num : Finset _) := by
    rintro ⟨x, r⟩ m ⟨x', r'⟩ m' u
    simp only [place, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (lt _)] at u
    have b : x < 2816 * θ.t.audits := mem_range.1 (mem_filter.1 (mem_product.1 m).1).1
    have b' : x' < 2816 * θ.t.audits := mem_range.1 (mem_filter.1 (mem_product.1 m').1).1
    have len : ((audited a θ.t.audits (List.range θ.t.candidates) 0).1.sort (· ≤ ·)).length = θ.t.audits := by rw [length_sort]; exact card
    have c := u.1.2
    rw [cand, cand, List.getD_eq_getElem _ _ (by rw [len]; omega), List.getD_eq_getElem _ _ (by rw [len]; omega),
      (Finset.sort_nodup _ _).getElem_inj_iff] at c
    exact Prod.ext (by have := u.2; dsimp only; omega) (Fin.ext u.1.1)
  simp only [k1, row, show (keyOf θ N).2.2.1 = θ.t.rounders.image num from rfl]
  rw [sum_image inj, sum_product, card_image_of_injOn (num_inj ok fit)]
  simp only [sum_image (num_inj ok fit)]
  rw [Find.RowOk, not_le] at h
  refine lt_of_eq_of_lt (by push_cast; rfl) (h.trans_eq (congrArg (fun x : ℤ => 500 * x ^ 2) (Eq.symm ?_)))
  refine sum_congr rfl fun x _ => sum_congr rfl fun i m => ?_
  have v : ((Fin.ofNat 64 (cand (θ.t.audits, θ.t.candidates) a x) : Fin 64) : ℕ) = cand (θ.t.audits, θ.t.candidates) a x := Nat.mod_eq_of_lt (lt x)
  have v' : ((place (θ.t.audits, θ.t.candidates) a (x, num i)).1.2 : ℕ) = cand (θ.t.audits, θ.t.candidates) a x := v
  have cor : num i ∈ (keyOf θ N).2.2.2.1 ↔ i ∈ G.corrupt := ⟨fun u => by
    obtain ⟨j, mj, w⟩ := mem_image.1 u; exact num_inj ok fit (mem_inter.1 mj).1 m w ▸ (mem_inter.1 mj).2,
    fun u => mem_image_of_mem _ (mem_inter.2 ⟨m, u⟩)⟩
  show flat (residue _ (seatAt θ (num i) _ _) _) (x % 2816) = flat (residue _ (θ.X i (cand (θ.t.audits, θ.t.candidates) a x)) _) (x % 2816)
  rw [seat_num ok fit m, v']
  refine congrArg (fun d => flat (residue θ.t.row (θ.X i (cand (θ.t.audits, θ.t.candidates) a x)) d) (x % 2816)) ?_
  by_cases c : i ∈ G.corrupt
  · rw [if_pos c]; refine congrArg (fun f => ditherOf θ.t.roundingRow (nth f)) (funext fun j => ?_)
    simp only [place, cor, if_pos c, ditherAt, v, ← nb]
    rw [show (keyOf θ N).2.2.2.2.2.1 (num i, Fin.ofNat 64 (cand (θ.t.audits, θ.t.candidates) a x)) = lowOf N (θ.src i (cand (θ.t.audits, θ.t.candidates) a x)) by
      simp only [keyOf, seat_num ok fit m, v]]
    show _ = cellAt g (θ.src i (cand (θ.t.audits, θ.t.candidates) a x)) _ _
    rcases u : θ.src i (cand (θ.t.audits, θ.t.candidates) a x) with y | y
    · rfl
    · simp only [lowOf, Sum.elim_inr, dif_pos (fit.2 _ _ y u)]; rfl
  · rw [if_neg c]; simp only [place, cor, if_neg c]
    exact ((hd i m _).symm.trans (congrArg (d i) v))
theorem chance_le (nu : Dig) : Row.chance g θ (List.ofFn nu) (fun D i => nth (D i)) ≤ mark (keyOf θ N) (auditAt g) (ditherAt g nu) := by
  let ext (U : (θ.t.rounders × Fin 64) × Fin 8 → Stream) (i : Party G) : ℕ → Pair :=
    if h : i ∈ θ.t.rounders then nth fun c : Fin 64 => ditherOf θ.t.roundingRow (nth fun j => U ((⟨i, h⟩, c), j)) else 0
  let F (U) := avg (unif Dig) fun dr => flag (θ.Past g (List.ofFn nu) (List.ofFn dr) (ext U))
  have left : Row.chance g θ (List.ofFn nu) (fun D i => nth (D i)) = avg (unif _) F := by
    rw [← avg_at (fun p : (θ.t.rounders × Fin 64) × Fin 8 => ((p.1.1.1, p.1.2), p.2)) (fun p p' e => by
      simp only [Prod.mk.injEq] at e; exact Prod.ext (Prod.ext (Subtype.ext e.1.1) e.1.2) e.2) F]
    unfold Row.chance Row.honest Finding.dithLaw
    simp only [each_pmap, Find.each_unif, avg_map]
    rw [← avg_curry, ← avg_curry]
    refine congrArg (avg _) (funext fun W => congrArg (avg _) (funext fun dr => congrArg flag (propext (Row.past_congr fit.1 fun i m c _ => ?_))))
    simp only [ext, dif_pos (mem_sdiff.1 m).1]; rfl
  rw [left, ← avg_at (fun p : (θ.t.rounders × Fin 64) × Fin 8 => ((num p.1.1.1, p.1.2), p.2)) (fun p p' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext (Subtype.ext (num_inj ok fit p.1.1.2 p'.1.1.2 e.1.1)) e.1.2) e.2) F]
  refine avg_mono _ fun H => avg_mono _ fun dr => ?_
  unfold flag; split_ifs with u v
  exacts [le_rfl, (v (past_ev g ok fit nu dr H _ (fun i m c => by simp only [ext, dif_pos m, nth, c.isLt, dif_pos]) u)).elim, zero_le, le_rfl]
end MoulinHelped.Linking.Soft
