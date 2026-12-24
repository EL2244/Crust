import Gyre.Async.Proof.Model.OpeningDef

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem mem_set_of_mem {α : Type} {l : List α} {i : ℕ} {v z : α} (h : z ∈ l) :
    z ∈ l.set i v ∨ l[i]? = some z := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  by_cases hki : k = i
  · subst hki
    exact Or.inr (List.getElem?_eq_getElem hk)
  · left
    rw [List.mem_iff_getElem]
    exact ⟨k, by simpa using hk, by rw [List.getElem_set_ne (Ne.symm hki)]⟩

theorem set_mem {α : Type} {l : List α} {i : ℕ} {v z : α} (h : l[i]? = some z) : v ∈ l.set i v := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.1 h).1
  rw [List.mem_iff_getElem]
  exact ⟨i, by simpa using hi, by simp⟩

theorem grows_set {σ σ' : State P A} {pid : ℕ} {x x' : Proc P A} (hx : σ.procs[pid]? = some x)
    (hp : σ'.procs = σ.procs.set pid x') (hm : ∀ y ∈ x.mem, y ∈ x'.mem) : Grows σ σ' := by
  rintro y ⟨z, hz, hy⟩
  rcases mem_set_of_mem (i := pid) (v := x') hz with h | h
  · exact ⟨z, hp ▸ h, hy⟩
  · rw [hx] at h
    cases h
    exact ⟨x', hp ▸ set_mem hx, hm _ hy⟩

theorem inv_set {σ σ' : State P A} (I : Inv c σ) {pid : ℕ} {x x' : Proc P A} (hx : σ.procs[pid]? = some x)
    (hp : σ'.procs = σ.procs.set pid x') (hparty : x'.party = x.party) (hm : ∀ y ∈ x.mem, y ∈ x'.mem)
    (hnew : ∀ y ∈ x'.mem, y ∈ x.mem ∨ FactOk c σ' x' y)
    (hnet : ∀ y ∈ σ'.net, y ∈ σ.net ∨ NetOk c σ' y)
    (hpr : ∀ s st run j j' pf pf', .proved s st run j pf ∈ x'.mem → .proved s st run j' pf' ∈ x'.mem → pf = pf') :
    Inv c σ' := by
  have g := grows_set hx hp hm
  refine ⟨fun z hz y hy => ?_, fun y hy => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hp] at hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact factOk_mono g rfl (fun _ k => k) (I.facts z hz y hy)
    · rcases hnew y hy with k | k
      · exact factOk_mono g hparty hm (I.facts x (List.mem_of_getElem? hx) y k)
      · exact k
  · rcases hnet y hy with k | k
    · exact netOk_mono g (I.net y k)
    · exact k
  · rw [hp] at hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact I.proved z hz
    · exact hpr
  · rw [hp] at hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact I.honest z hz
    · rw [hparty]
      exact I.honest x (List.mem_of_getElem? hx)

abbrev withFacts (x : Proc P A) (r : Res P A) : Proc P A := { x with mem := r.facts ++ x.mem }

theorem factOk_with {z : Fact P A} (h : FactOk c σ x z) : FactOk c σ (withFacts x r) z :=
  factOk_mono (x := x) (x' := withFacts x r) (fun _ k => k) rfl (fun _ k => List.mem_append_right _ k) h

variable (c) in
def AddsOk (σ : State P A) (pid : ℕ) (x : Proc P A) (r : Res P A) : Prop :=
  (∀ y ∈ r.facts, FactOk c σ (withFacts x r) y) ∧ (∀ m ∈ r.posts, NetOk c σ ⟨pid, x.party, m⟩) ∧
    ∀ s st run j pf, .proved s st run j pf ∈ r.facts →
      (∀ j' pf', .proved s st run j' pf' ∉ x.mem) ∧ ∀ j' pf', .proved s st run j' pf' ∈ r.facts → pf' = pf

theorem inv_add {σ : State P A} (I : Inv c σ) {pid : ℕ} {x : Proc P A} (hx : σ.procs[pid]? = some x)
    {r : Res P A} (h : AddsOk c σ pid x r) : Inv c (σ.add pid x r) := by
  have hm : ∀ y ∈ x.mem, y ∈ (withFacts x r).mem := fun y k => List.mem_append_right _ k
  have g : Grows σ (σ.add pid x r) := grows_set hx rfl hm
  refine inv_set I hx rfl rfl hm (fun y hy => ?_) (fun y hy => ?_) (fun s st run j j' pf pf' k k' => ?_)
  · rcases List.mem_append.1 hy with k | k
    · exact Or.inr (factOk_mono g rfl (fun _ k => k) (h.1 y k))
    · exact Or.inl k
  · have hy' : y ∈ σ.net ++ r.posts.map fun m => (⟨pid, x.party, m⟩ : Ev P (P × Msg P A)) := hy
    rcases List.mem_append.1 hy' with k | k
    · exact Or.inl k
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 k
      exact Or.inr (netOk_mono g (h.2.1 m hm'))
  · have hxm := List.mem_of_getElem? hx
    rcases List.mem_append.1 k with k | k <;> rcases List.mem_append.1 k' with k' | k'
    · exact ((h.2.2 s st run j pf k).2 j' pf' k').symm
    · exact absurd k' ((h.2.2 s st run j pf k).1 j' pf')
    · exact absurd k ((h.2.2 s st run j' pf' k').1 j pf)
    · exact I.proved x hxm s st run j j' pf pf' k k'

theorem inv_append {σ σ' : State P A} (I : Inv c σ) {z : Proc P A} (hp : σ'.procs = σ.procs ++ [z])
    (hz : z.mem = []) (hzc : c.cor z.party = false) (hn : σ'.net = σ.net) : Inv c σ' := by
  have g : Grows σ σ' := fun y ⟨x, hx, hy⟩ => ⟨x, by rw [hp]; exact List.mem_append_left _ hx, hy⟩
  refine ⟨fun x hx y hy => ?_, fun y hy => netOk_mono g (I.net y (hn ▸ hy)),
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hp] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact factOk_mono g rfl (fun _ k => k) (I.facts x hx y hy)
    · rw [List.mem_singleton] at hx
      subst hx
      rw [hz] at hy
      cases hy
  · rw [hp] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact I.proved x hx
    · rw [List.mem_singleton] at hx
      subst hx
      intro s st run j j' pf pf' k
      rw [hz] at k
      cases k
  · rw [hp] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact I.honest x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hzc

def Plain : Fact P A → Bool
  | .made _ _ pay => !openFrame pay
  | .got _ _ pay => !openFrame pay
  | .opened .. | .used .. | .held .. | .joined .. | .digestEchoed _ | .digestHeld _ | .proved .. | .proofEchoed ..
  | .proofHeld .. | .ends .. | .took .. | .result .. => false
  | _ => true

theorem factOk_plain {σ : State P A} {x : Proc P A} {y : Fact P A} (h : Plain y = true) : FactOk c σ x y := by
  cases y
  case made s l pay =>
    intro ho
    simp [Plain, ho] at h
  case got s l pay =>
    intro ho
    simp [Plain, ho] at h
  all_goals trivial

theorem toAll_plain {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} (h : ∀ l, openFrame (pay l) = false) :
    ∀ y ∈ toAll s j pay, Plain y = true := by
  intro y hy
  rcases mem_toAll hy with rfl | ⟨l, rfl⟩ <;> simp [Plain, h]

theorem addsOk_plain {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (hf : ∀ y ∈ r.facts, Plain y = true)
    (hp : ∀ m ∈ r.posts, ∀ fr, m.2 ≠ .frame fr) : AddsOk c σ pid x r :=
  ⟨fun y hy => factOk_plain (hf y hy), fun m hm fr e => absurd e (hp m hm fr), fun s st run j pf k => by cases hf _ k⟩

theorem addsOk_facts {σ : State P A} {pid : ℕ} {x : Proc P A} {fs : List (Fact P A)}
    (hf : ∀ y ∈ fs, FactOk c σ (withFacts x { facts := fs }) y) (hp : ∀ s st run j pf, .proved s st run j pf ∉ fs) :
    AddsOk c σ pid x { facts := fs } :=
  ⟨hf, by simp, fun s st run j pf k => absurd k (hp s st run j pf)⟩

end Opening

end Gyre.Async
