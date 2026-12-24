import MoulinHelped.Witness.Specs.WitSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped

def duo : Setup := ⟨3, 1, 0, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
def duoSeat : Party duo := ⟨0, by decide⟩
def duoOther : Party duo := ⟨1, by decide⟩
theorem duo_on0 : duo.members 0 = univ := by ext j; simp [Setup.members, duo]
theorem duo_onne {ρ : ℕ} (h : ρ ≠ 0) : duo.members ρ = ∅ := by
  apply eq_empty_of_forall_notMem; intro j hj; rw [Setup.members, mem_filter] at hj; exact h hj.2.symm
theorem duo_ok : duo.Ok := by
  refine ⟨fun j => ⟨by simp [duo], by have := j.2; simp only [duo] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · exact (card_le_card inter_subset_right).trans (by simp [duo])
  · by_cases h : ρ = 0
    · subst h; right; rw [duo_on0]; exact ⟨by simp [duo], by show 3 ≤ #(univ : Finset (Fin 3)); simp, rfl⟩
    · left; exact duo_onne h
def duoTask : Task duo := .batch univ ⟨0, 0, 0, default, 0⟩ ⟨4, 0, 0, {1, 2}⟩
def duoOpen : Broadcast duo := { request := ([0], []), fast := true }
def duoReply : Broadcast duo := {}
def duoDg (s : ℕ) : Transcript duo := ⟨duoTask, List.replicate s duoReply ++ [duoOpen]⟩
def duoStep : ℕ → Step | 0 => .w 0 0 | 1 => .testValue fun _ => some 0 | 2 => .accept fun _ => some 0 | _ => .release fun _ => some 0
def duoCall (s : ℕ) : Brief.Call duo :=
  let c : Brief.Call duo := ⟨0, duoSeat, duoDg s, fun _ => True, fun _ => 0, duoStep s, 0, 0, 0, 0, 0⟩
  { c with holds := if Brief.stage c.step < 3 then fun _ => True else
      fun v => ∀ k, c.Own k → ((c.dg.past.headD {}).sum k).2 + (v k).2 = 0 }
def duoCaller : Brief.Caller duo Unit :=
  .ask (.inl 0) fun _ => .ask (.inr (duoCall 0)) fun _ => .ask (.inr (duoCall 1)) fun _ =>
    .ask (.inr (duoCall 2)) fun _ => .ask (.inr (duoCall 3)) fun _ => .ret ()

theorem duo_keepers : duoTask.signers = {duoSeat, duoOther} := by decide
theorem duo_honest (s : ℕ) : Brief.honest (duoDg s) = {duoSeat, duoOther} := by
  simp only [Brief.honest, duoDg, duo_keepers]; rfl
theorem duo_stage (s : ℕ) (hs : s ≤ 3) : Brief.stage (duoCall s).step = s := by
  interval_cases s <;> rfl
theorem duo_ts (s : ℕ) (hs : s ≤ 3) : (duoCall s).ts = [0] := by
  simp only [Brief.Call.ts, duo_stage s hs]
  simp [duoCall, duoDg, duoOpen, List.getD]
theorem duo_live (s : ℕ) (hs : s ≤ 3) : (duoCall s).live = [0] := by
  simp only [Brief.Call.live, duo_ts s hs]
  interval_cases s <;> simp [duoCall, duoStep, Brief.names]
theorem duo_first (s : ℕ) (hs : s ≤ 3) : (duoCall s).first = duoDg 0 := by
  simp only [Brief.Call.first, duo_stage s hs, Brief.back]
  simp [duoCall, duoDg]

theorem duo_formed (s : ℕ) (hs : s ≤ 3) : (duoCall s).Formed where
  seat := ⟨by rw [show (duoCall s).dg = duoDg s from rfl, duo_honest]; exact mem_insert_self _ _,
    by rw [show (duoCall s).dg.task = duoTask from rfl, duo_keepers]; decide⟩
  stage := ⟨by rw [duo_stage s hs]; exact hs, by rw [duo_stage s hs]; simp [duoCall, duoDg]⟩
  ts := by rw [duo_ts s hs]; simp
  holds := rfl
  shown := fun _ _ _ _ => rfl
  plain := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

theorem duo_sums (l : Brief.Trail duo) (s : ℕ) (hl : ∀ x y, (.inr x, y) ∈ l → x.seat = duoSeat) :
    Brief.Sums l (.inr (duoCall s)) := by
  refine ⟨by funext k; simp [duoCall, cut]; rfl, fun x hx => ?_⟩
  have hm : duoOther ∈ (Brief.honest (duoCall s).dg).erase (duoCall s).seat := by
    rw [show (duoCall s).dg = duoDg s from rfl, duo_honest, show (duoCall s).seat = duoSeat from rfl]; decide
  obtain ⟨h1, h2, -⟩ := hx duoOther hm
  exact absurd ((h2.symm.trans (hl _ _ h1))) (by decide)

theorem duo_beside {r s : ℕ} (h : r < s) (hs : s ≤ 3) : (duoCall s).Beside (duoCall r) where
  same := fun e => absurd (congrArg (fun d : Transcript duo => d.past.length) e) (by simp [duoCall, duoDg]; omega)
  batch := fun _ => ⟨rfl, rfl⟩
  chain := fun _ _ => by rw [duo_first r (by omega), duo_first s hs, if_pos rfl, duo_stage r (by omega), duo_stage s hs]; exact h

theorem duo_follows (s : ℕ) (h1 : 1 ≤ s) (h3 : s ≤ 3) : (duoCall s).Follows (duoCall (s - 1)) := by
  have a := duo_stage (s - 1) (by omega); have b := duo_stage s h3
  refine ⟨rfl, rfl, ?_, by rw [a, b]; omega, fun _ => ?_, fun gv hg => ?_⟩
  · show duoDg (s - 1) = Brief.back (duoDg s) 1
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    simp [duoDg, Brief.back, List.replicate_succ]
  · rw [duo_live _ (by omega), duo_live s h3]
  · interval_cases s <;> simp_all [duoCall, duoStep]

theorem duo_ok_call (l : Brief.Trail duo) (s : ℕ) (hs : s ≤ 3) (hl : ∃ y, (.inl 0, y) ∈ l)
    (hb : ∀ x y, (.inr x, y) ∈ l → ∃ r < s, x = duoCall r)
    (hf : 0 < s → (.inr (duoCall (s - 1)), true) ∈ l) : Brief.Ok l (.inr (duoCall s)) := by
  refine ⟨duo_formed s hs, hl, fun x y hx => ?_, fun h0 => ⟨_, hf (by rw [duo_stage s hs] at h0; exact h0), ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := hb x y hx; exact duo_beside hr hs
  · exact duo_follows s (by rw [duo_stage s hs] at h0; exact h0) hs

theorem duo_seat {l : Brief.Trail duo} (hb : ∀ x y, (.inr x, y) ∈ l → ∃ r, x = duoCall r) :
    ∀ x y, (.inr x, y) ∈ l → x.seat = duoSeat := fun x y h => by obtain ⟨r, rfl⟩ := hb x y h; rfl

theorem reaches : Reaches := by
  refine ⟨duo, Unit, duoCaller, duo_ok, ?_, fun n hn => ?_⟩
  · refine ⟨⟨⟨show 0 < 1 by norm_num, fun _ h => List.not_mem_nil h⟩, trivial⟩, fun r hr => ?_⟩
    have hr : r = none := hr
    subst hr
    refine ⟨⟨duo_ok_call _ 0 (by norm_num) ⟨_, List.mem_singleton_self _⟩ (fun x y h => by simp at h) (fun h => absurd h (by norm_num)),
      duo_sums _ 0 (fun x y h => by simp at h)⟩, fun r₀ hr₀ => ?_⟩
    have e₀ : r₀.isSome = true := hr₀ (by rw [duo_stage 0 (by norm_num)]; norm_num)
    rw [e₀]
    have b₁ : ∀ x y, (Sum.inr x, y) ∈ [((Sum.inr (duoCall 0) : Brief.Ask duo), true), (.inl 0, false)] → ∃ r < 1, x = duoCall r :=
      fun x y h => ⟨0, by norm_num, by simp at h; exact h.1⟩
    refine ⟨⟨duo_ok_call _ 1 (by norm_num) ⟨false, by simp⟩ b₁ (fun _ => by simp),
      duo_sums _ 1 (duo_seat fun x y h => let ⟨r, _, e⟩ := b₁ x y h; ⟨r, e⟩)⟩, fun r₁ hr₁ => ?_⟩
    have e₁ : r₁.isSome = true := hr₁ (by rw [duo_stage 1 (by norm_num)]; norm_num)
    rw [e₁]
    have b₂ : ∀ x y, (Sum.inr x, y) ∈ [((Sum.inr (duoCall 1) : Brief.Ask duo), true), (.inr (duoCall 0), true), (.inl 0, false)] →
        ∃ r < 2, x = duoCall r := fun x y h => by
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [⟨1, by norm_num, rfl⟩, ⟨0, by norm_num, rfl⟩]
    refine ⟨⟨duo_ok_call _ 2 (by norm_num) ⟨false, by simp⟩ b₂ (fun _ => by simp),
      duo_sums _ 2 (duo_seat fun x y h => let ⟨r, _, e⟩ := b₂ x y h; ⟨r, e⟩)⟩, fun r₂ hr₂ => ?_⟩
    have e₂ : r₂.isSome = true := hr₂ (by rw [duo_stage 2 (by norm_num)]; norm_num)
    rw [e₂]
    have b₃ : ∀ x y, (Sum.inr x, y) ∈ [((Sum.inr (duoCall 2) : Brief.Ask duo), true), (.inr (duoCall 1), true),
        (.inr (duoCall 0), true), (.inl 0, false)] → ∃ r < 3, x = duoCall r := fun x y h => by
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [⟨2, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨0, by norm_num, rfl⟩]
    refine ⟨⟨duo_ok_call _ 3 (by norm_num) ⟨false, by simp⟩ b₃ (fun _ => by simp),
      duo_sums _ 3 (duo_seat fun x y h => let ⟨r, _, e⟩ := b₃ x y h; ⟨r, e⟩)⟩, fun _ _ => trivial⟩
  · have step (c : Brief.Call duo) (k : Option Vals → Brief.Caller duo Unit) (r : Option Vals) (hr : Brief.Fits (.inr c) r)
        (h : AsksAt n (k r)) : AsksAt n (.ask (.inr c) k) := .inr ⟨r, hr, h⟩
    have here (s : ℕ) (hs : s ≤ 3) (e : s = n) (k : Option Vals → Brief.Caller duo Unit) : AsksAt n (.ask (.inr (duoCall s)) k) :=
      .inl ⟨_, rfl, by rw [duo_stage s hs, e], by rw [duo_live s hs]; simp⟩
    refine .inr ⟨none, rfl, ?_⟩
    interval_cases n
    · exact here 0 (by norm_num) rfl _
    · exact step _ _ (some 0) (fun _ => rfl) (here 1 (by norm_num) rfl _)
    · exact step _ _ (some 0) (fun _ => rfl) (step _ _ (some 0) (fun _ => rfl) (here 2 (by norm_num) rfl _))
    · exact step _ _ (some 0) (fun _ => rfl) (step _ _ (some 0) (fun _ => rfl) (step _ _ (some 0) (fun _ => rfl)
        (here 3 (by norm_num) rfl _)))
end MoulinHelped.Fast.Witness
