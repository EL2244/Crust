import Rime.Proof.HashBytes.CleanSize
import Rime.Proof.HashBytes.OrderBase
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Common Rime.Encoding
variable {Q α β : Type} {R : Q → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop}
abbrev Safe (good : Q → Prop) (rare : (x : Q) → R x → Prop) (p : Prog Q R α) : Prop := Proper good rare p fun _ => True
theorem safe_then {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : Safe good rare p) (h' : ∀ a, Proper good rare (f a) P) :
    Proper good rare (p >>= f) P := proper_bind h fun a _ => h' a
theorem safe_call {x : Q} (h : good x) : Safe good rare (call x : Prog Q R (R x)) := proper_call h fun _ => .inr trivial
theorem safe_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Safe good rare (f i)) : Safe good rare (each n f) :=
  proper_mono (proper_each h) fun _ _ => trivial
theorem safe_map {p : Prog Q R α} (f : α → β) (h : Safe good rare p) : Safe good rare (f <$> p) := proper_map h
theorem plainly_of {G : Setting} {l : List (Note G)} (h : ∀ ct pts, .answer ct pts ∉ l) : Plainly l := fun ct pts e => (h ct pts e).elim
theorem plainly_give {G : Setting} {ct pts} (h : ∀ x ∈ pts, ¬ Headed (Prod.snd x)) : Plainly [(.answer ct pts : Note G)] := fun _ _ e => by
  obtain ⟨-, rfl⟩ := Note.answer.inj (List.mem_singleton.1 e); exact h

section Open
variable {ℓ : Line} {W : World ℓ.n} (w : Wire (Open.setting ℓ W)) (hn : ℓ.n ≤ 5) (ht : ℓ.t ≤ 5) (hk : ℓ.K ≤ 900)
abbrev Safe8 (p : Open.Z ℓ W α) : Prop := Safe (GoodAsk (codeOpen w)) RareAsk p
def ok8 (s : Open.Link ℓ W) : Prop := ∀ k c, s.other = some (k, some c) → Bare c.mu
theorem own8 (u : Use) : Safe8 w (Open.own u) := safe_call trivial
include hn ht hk
theorem h8 (x : Open.Point ℓ W) (h : ∀ gid mu S pick cms sealed, x = .ct gid mu S pick cms sealed → mu.length = 64) :
    Safe8 w (Open.H x) := safe_call ⟨trivial, sizeOpen hn ht hk x h⟩
theorem seeds8 (g a f) : Safe8 w (Open.seeds g a f) :=
  safe_then (h8 w hn ht hk _ nofun) fun _ => safe_then (own8 w _) fun _ => trivial
theorem opened8 (g a s) : Safe8 w (Open.opened g a s) :=
  safe_each fun _ => safe_then (h8 w hn ht hk _ nofun) fun _ => safe_then (h8 w hn ht hk _ nofun) fun _ => trivial
theorem offer8 (g a) : Safe8 w (Open.offer g a) := safe_then (proper_sample _) fun _ => safe_then (seeds8 w hn ht hk ..) fun _ =>
  safe_then (opened8 w hn ht hk ..) fun _ => safe_then (h8 w hn ht hk _ nofun) fun _ => trivial
theorem values8 (g a k) : Safe8 w (Open.values g a k) :=
  safe_then (seeds8 w hn ht hk ..) fun _ => safe_then (opened8 w hn ht hk ..) fun _ => safe_then (h8 w hn ht hk _ nofun) fun _ =>
    safe_then (safe_each fun _ => h8 w hn ht hk _ nofun) fun _ => safe_then (own8 w _) fun _ => safe_then (own8 w _) fun _ =>
      safe_then (h8 w hn ht hk _ nofun) fun _ => trivial
theorem cleanOpen : Clean (codeOpen w) := ⟨ok8, nofun, fun g a room x s half ok => by
  show Proper _ _ (Open.step g a room x s) _
  have same : ok8 s ∧ Plainly (G := Open.setting ℓ W) [] := ⟨ok, plainly_of nofun⟩
  have gone : ok8 (W := W) ⟨s.offer, none⟩ ∧ Plainly (G := Open.setting ℓ W) [] := ⟨nofun, plainly_of nofun⟩
  cases x with
  | offer =>
    rw [Open.step]
    exact proper_ite (fun _ => safe_then (offer8 w hn ht hk g a) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | commit u salt S =>
    rw [Open.step]; split
    · exact proper_ite (fun _ => safe_then (values8 w hn ht hk ..) fun _ => proper_ite (fun _ => safe_then (offer8 w hn ht hk g a)
        fun _ => ⟨nofun, plainly_of (by simp)⟩) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
    · exact same
  | reveal u pick cms sealed ctx M =>
    rw [Open.step]; split
    · refine proper_ite (fun _ => safe_then (values8 w hn ht hk ..) fun v => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_digest (fine_ask (codeOpen w)) half _) fun mu b => safe_then
        (h8 w hn ht hk _ fun _ _ _ _ _ _ e => by cases e; exact b.1) fun ct => proper_ite (fun _ => safe_then (own8 w _) fun rnd => ?_) fun _ => gone
      refine proper_pure ?_
      cases W.identity.sign _ _ _ rnd
      · exact gone
      · exact ⟨fun _ _ e => by cases e; exact b, plainly_of (by simp)⟩
    · exact same
  | sign u sd sig =>
    rw [Open.step]; split
    · rename_i k c e
      refine proper_ite (fun _ => safe_then (safe_each fun _ => proper_ite (fun _ => h8 w hn ht hk _ nofun) fun _ => trivial) fun o =>
        proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_each fun _ => proper_steer (fine_ask (codeOpen w)) _ _ _ (ok k c e) _) fun p hp =>
        safe_then (values8 w hn ht hk ..) fun v => safe_then (own8 w _) fun _ => safe_then (safe_each fun m =>
          proper_elim (fun _ => trivial) fun _ _ => safe_then (h8 w hn ht hk _ nofun) fun _ => trivial) fun r =>
        ⟨nofun, plainly_give fun x hx => ?_⟩
      obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 hx
      obtain ⟨y, hy, hm⟩ := Option.bind_eq_some_iff.1 hm
      split_ifs at hm
      cases hm; exact (hp m y hy).1
    · exact same⟩
end Open

section Masked
variable {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (hn : ρ.n ≤ 5) (ht : ρ.t ≤ 5) (hk : ρ.K ≤ 900)
  (hf : w.pre.length ≤ 16)
abbrev Safe7 (p : Masked.Z ρ W α) : Prop := Safe (GoodAsk (codeMasked w)) RareAsk p
def ok7 (s : Masked.Link ρ W) : Prop := ∀ k c, s.other = some (k, some c) → Bare c.mu
theorem own7 (u : Use) : Safe7 w (Masked.own u) := safe_call trivial
include hn ht hk hf
theorem h7 (x : Masked.Point ρ W) (s : SizedMasked x) (h : ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64) :
    Safe7 w (Masked.H x) := safe_call ⟨s, sizeMasked hn ht hk hf x s h⟩
theorem offer7 : Safe7 w Masked.offer := safe_then (proper_sample _) fun _ => h7 w hn ht hk hf _ trivial nofun
theorem values7 (g a u salt) : Safe7 w (Masked.values g a u salt) :=
  safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => safe_then (safe_each fun _ => safe_then (h7 w hn ht hk hf _ trivial nofun)
    fun _ => safe_map _ (own7 w _)) fun _ => safe_then (own7 w _) fun _ => safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => trivial
theorem share7 (a S v X k c) : Safe7 w (Masked.share a S v X k c) := by
  unfold Masked.share
  refine safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => safe_then (own7 w _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  refine safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => safe_then ?_ fun _ => trivial
  exact safe_then (safe_each fun _ => proper_ite (fun _ => safe_map _ (safe_call trivial)) fun _ => trivial) fun _ => trivial
theorem cleanMasked : Clean (codeMasked w) := ⟨ok7, nofun, fun g a room x s half ok => by
  show Proper _ _ (Masked.step g a room x s) _
  have same : ok7 s ∧ Plainly (G := Masked.setting ρ W) [] := ⟨ok, plainly_of nofun⟩
  have gone : ok7 (W := W) ⟨s.offer, none⟩ ∧ Plainly (G := Masked.setting ρ W) [] := ⟨nofun, plainly_of nofun⟩
  cases x with
  | offer =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (offer7 w hn ht hk hf) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | commit u salt =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (values7 w hn ht hk hf ..) fun _ => proper_ite (fun _ => safe_then (offer7 w hn ht hk hf)
      fun _ => ⟨nofun, plainly_of (by simp)⟩) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · refine proper_ite (fun _ => safe_then (values7 w hn ht hk hf ..) fun v => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_digest (fine_ask (codeMasked w)) half _) fun mu b => safe_then
        (h7 w hn ht hk hf _ trivial fun _ _ _ _ _ e => by cases e; exact b.1) fun ct => proper_pure ?_
      split
      · exact ⟨fun _ _ e => by cases e; exact b, plainly_of (by simp)⟩
      · exact gone
    · exact same
  | sign u sd =>
    rw [Masked.step]; split
    · rename_i k c e
      refine proper_ite (fun _ => safe_then (safe_each fun _ => proper_ite (fun _ => h7 w hn ht hk hf _ trivial nofun) fun _ => trivial)
        fun o => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_each fun _ => proper_steer (fine_ask (codeMasked w)) _ _ _ (ok k c e) _) fun p hp =>
        proper_ite (fun _ => safe_then (h7 w hn ht hk hf _ (fun m => ?_) nofun) fun X => safe_then (values7 w hn ht hk hf ..) fun v =>
          safe_then (safe_each fun m => proper_elim (fun _ => trivial) fun _ _ => share7 w hn ht hk hf ..) fun z =>
          ⟨nofun, plainly_give fun x hx => ?_⟩) fun _ => gone
      · show List.length ((p m).elim _ _) = 48
        cases e : p m with
        | none => exact List.length_replicate
        | some y => exact (hp m y e).2
      · obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 hx
        obtain ⟨_, -, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
        exact (hp m y hy).1
    · exact same⟩
end Masked
theorem cleans : Cleans :=
  have a : ∀ ℓ ∈ lines, ℓ.n ≤ 5 ∧ ℓ.t ≤ 5 ∧ ℓ.K ≤ 900 := by decide
  have b : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 := by decide +kernel
  ⟨fun ℓ h _ w => cleanOpen w (a ℓ h).1 (a ℓ h).2.1 (a ℓ h).2.2, fun ρ h _ w f => cleanMasked w (b ρ h).1 (b ρ h).2.1 (b ρ h).2.2 f⟩
end Rime.Whole
