import SeedEngine.Setup.Proof.HonestTools
/-! An honest run stores. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
namespace Net

variable {G : Setting} {L Q σ : Type} {R : Q → Type}

section End
variable (g : Fn G L) (x : G.Named) (links : G.H → G.H → L)

/-- Both ends of each pair read one function. -/
def Twin : Prop := ∀ j ∈ G.holders x.1, ∀ l ∈ G.holders x.1, j ≠ l → ∀ (k k' : G.S → G.K) w,
  get g ⟨j, x, links j, k⟩ l w = get g ⟨l, x, links l, k'⟩ j w
/-- The run of `j` after it has dealt. -/
abbrev dealtAt (j : G.H) : G.Live L := derived g ⟨j, x, links j, 0⟩
/-- The run of `j` after it has taken what the makers sent. -/
abbrev takenAt (j : G.H) : G.Live L := taken g (dealtAt g x links j) fun U => padded g (dealtAt g x links (G.maker x.1 U)) j U

variable {g x links}
theorem taken_keys (ok : G.Ok) (tw : Twin g x links) {j U} (h : j ∈ G.members x.1 U) :
    (takenAt g x links j).keys U = get g ⟨G.maker x.1 U, x, links (G.maker x.1 U), 0⟩ (G.next x.1 U) (.key U) := by
  obtain ⟨sub, k⟩ := ok x.1 U
  obtain ⟨a, b, ne⟩ := k ⟨j, h⟩
  have dm : Derives x.1 U (G.maker x.1 U) := ⟨a, .inl rfl⟩
  by_cases c : Gets x.1 U j
  · simp only [taken, derived, padded, c, dm, if_true, true_and, partner]
    rw [tw _ (sub a) j (sub h) c.2.1.symm, add_sub_cancel_right]
  · have d : j = G.maker x.1 U ∨ j = G.next x.1 U := by_contra fun n => c ⟨h, fun e => n (.inl e), fun e => n (.inr e)⟩
    simp only [taken, derived, c, if_false, if_pos (show Derives x.1 U j from ⟨h, d⟩), partner]
    rcases d with d | d
    · rw [if_pos d, ← d]
    · rw [if_neg (d ▸ ne.symm), d]; exact tw _ (sub b) _ (sub a) ne.symm ..

theorem taken_both (ok : G.Ok) (tw : Twin g x links) (j l) : (takenAt g x links j).both l = (takenAt g x links l).both j := by
  funext U
  have e : U ∈ common x.1 j l ↔ U ∈ common x.1 l j := by simp [common, and_comm]
  by_cases c : U ∈ common x.1 j l
  · have c' := c
    simp only [common, mem_filter, mem_univ, true_and] at c'
    exact (if_pos c).trans ((taken_keys ok tw c'.1).trans ((if_pos (e.1 c)).trans (taken_keys ok tw c'.2)).symm)
  · exact (if_neg c).trans (if_neg fun k => c (e.2 k)).symm

variable {h : (c : Q) → σ → PMF (R c × σ)} (π : σ → G.State L) {run : G.H → G.Id}

/-- A program makes one move of the honest parties. -/
def Makes (h : (c : Q) → σ → PMF (R c × σ)) (π : σ → G.State L) (g : Fn G L) (c : G.Call L) (p : Prog Q R c.Ans) : Prop :=
  ∀ s, Sure h p s fun a s' => ∃ W, Move g (π s) c a (π s') W

theorem frame (inj : Set.InjOn run (G.holders x.1)) {j} (hj : j ∈ G.holders x.1) (s : G.State L) (v) :
    ∀ l ∈ G.holders x.1, l ≠ j → update s (run j) v (run l) = s (run l) :=
  fun _ hl ne => update_of_ne (fun c => ne (inj hl hj c)) ..

theorem relayEnd_kept (ok : G.Ok) (tw : Twin g x links) (inj : Set.InjOn run (G.holders x.1)) {sent echo finish result}
    (he : ∀ m y, Makes h π g (.inl (.echo m y)) (echo m y)) (hf : ∀ m y, Makes h π g (.inl (.finish m y)) (finish m y))
    (hr : ∀ m, Makes h π g (.inr (.result m)) (result m)) {s : σ}
    (hs : ∀ j ∈ G.holders x.1, sent j = some (padded g (dealtAt g x links j)) ∧ π s (run j) = .dealt (dealtAt g x links j)) :
    Sure h (relayEnd x.1 run sent echo finish result) s fun v s' => AllStored x.1 v ∧
      ∀ j ∈ G.holders x.1, π s' (run j) = .stored (takenAt g x links j) := by
  have got (j) : taken g (dealtAt g x links j) (fun U => (sent (G.maker x.1 U)).getD 0 j U) = takenAt g x links j := by
    simp only [taken]
    congr 1
    funext U
    split_ifs with c
    · rw [(hs _ ((ok x.1 U).1 ((ok x.1 U).2 ⟨j, c.1⟩).1)).1]; rfl
    · rfl
  refine (Sure.holders (view := fun j s => π s (run j)) (Pre := fun j v => v = .dealt (dealtAt g x links j))
    (Post := fun j a v => a = some (tags g (takenAt g x links j)) ∧ v = .echoed (takenAt g x links j))
    (fun j hj s e => (he _ _ s).mono fun a s' ⟨_, mv⟩ => ?step0) fun j hj => (hs j hj).2).bind fun macs s₁ k₁ => ?_
  case step0 =>
    obtain ⟨a, b⟩ := move_of_echo mv e
    rw [got] at a b
    exact ⟨⟨a, by rw [b, update_self]⟩, b ▸ frame inj hj _ _⟩
  refine (Sure.holders (view := fun j s => π s (run j)) (Pre := fun j v => v = .echoed (takenAt g x links j))
    (Post := fun j _ v => v = .stored (takenAt g x links j))
    (fun j hj s e => Sure.map ((hf _ _ s).mono fun a s' ⟨_, mv⟩ => ?step1)) fun j hj => (k₁ j hj).2).bind fun _ s₂ k₂ => ?_
  case step1 =>
    have b := move_of_finish mv e fun l hl => by
      obtain ⟨ne, hl⟩ : l ≠ j ∧ l ∈ G.holders x.1 := mem_erase.1 hl
      beta_reduce
      rw [(k₁ l hl).1, Option.getD_some, tags, if_pos (show j ∈ (takenAt g x links l).peers from mem_erase.2 ⟨ne.symm, hj⟩),
        taken_both ok tw l j]
      exact tw l hl j hj ne ..
    exact ⟨by rw [b, update_self], b ▸ frame inj hj _ _⟩
  refine (Sure.holders (view := fun j s => π s (run j)) (Pre := fun j v => v = .stored (takenAt g x links j))
    (Post := fun j a v => a = some (takenAt g x links j).result ∧ v = .stored (takenAt g x links j))
    (fun j hj s e => (hr _ s).mono fun a s' ⟨_, mv⟩ => ?step2) k₂).mono fun v _ k => ⟨⟨G.hashName x, _, fun j hj =>
      ⟨_, (k j hj).1, rfl, rfl, rfl, fun U => if_ctx_congr Iff.rfl (fun c => congrArg some (taken_keys ok tw c)) fun _ => rfl⟩⟩,
      fun j hj => (k j hj).2⟩
  obtain ⟨a, b⟩ := move_of_result mv e
  exact ⟨⟨a, by rw [b]; exact e⟩, fun _ _ _ => by rw [b]⟩

theorem relayEnd_sure (ok : G.Ok) (tw : Twin g x links) (inj : Set.InjOn run (G.holders x.1)) {sent echo finish result}
    (he : ∀ m y, Makes h π g (.inl (.echo m y)) (echo m y)) (hf : ∀ m y, Makes h π g (.inl (.finish m y)) (finish m y))
    (hr : ∀ m, Makes h π g (.inr (.result m)) (result m)) {s : σ}
    (hs : ∀ j ∈ G.holders x.1, sent j = some (padded g (dealtAt g x links j)) ∧ π s (run j) = .dealt (dealtAt g x links j)) :
    Sure h (relayEnd x.1 run sent echo finish result) s fun v _ => AllStored x.1 v :=
  (relayEnd_kept π ok tw inj he hf hr hs).mono fun _ _ k => k.1

/-- The first round: each holder draws a salt. The view of a holder may hold more than its run. -/
theorem start_sure {τ : G.Terms} (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt) (inj : Set.InjOn run (G.holders τ)) {start}
    (hs : ∀ j, Makes h π g (.inl (.start (run j) j τ)) (start j)) {s : σ} (e : π s = blank G L) :
    Sure h (atHolders τ start) s fun v s' => ∀ j ∈ G.holders τ, π s' (run j) = .salted j τ ((v j).getD (Classical.arbitrary _)) := by
  refine Sure.holders (view := fun j s => π s (run j)) (Pre := fun _ v => v = .unused)
    (Post := fun j a v => v = .salted j τ (a.getD (Classical.arbitrary _)))
    (fun j hj s e => (hs _ s).mono fun a s' ⟨_, mv⟩ => ?step3) fun j _ => by rw [e]
  obtain ⟨y, a, b⟩ := move_of_start mv e (hon j hj) hj
  exact ⟨by rw [b, update_self, a]; rfl, b ▸ frame (x := (τ, fun _ => none)) inj hj _ _⟩
end End

theorem relay_sure (ok : G.Ok) {τ : G.Terms} {run : G.H → G.Id} {links : G.H → G.H → L} (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt)
    (inj : Set.InjOn run (G.holders τ)) {g : Fn G L} (tw : ∀ y, Twin g (τ, y) links) :
    Sure (fun c s => fixed g (honest c s)) (relay τ run links) (blank G L) fun v _ => AllStored τ v := by
  have mk (c : G.Call L) : Makes (fun c s => fixed g (honest c s)) id g c (.ask c .ret) := fun s => .ask fun r hr => fixed_move hr
  refine (start_sure id hon inj (fun _ => mk _) rfl).bind fun salts s₁ k₁ => ?_
  set y := fun l => (salts l).getD (Classical.arbitrary _)
  refine (Sure.holders (view := fun j s => s (run j)) (Pre := fun j v => v = .salted j τ (y j))
    (Post := fun j _ v => v = .named j (naming τ y)) (fun j hj s e => (mk _ s).mono fun a s' ⟨_, mv⟩ => ?step4) k₁).bind
    fun _ s₂ k₂ => ?_
  case step4 =>
    obtain ⟨-, b⟩ := move_of_name mv e
    exact ⟨by rw [show s' = _ from b, update_self], (show s' = _ from b) ▸ frame (x := naming τ y) inj hj _ _⟩
  refine (Sure.holders (view := fun j s => s (run j)) (Pre := fun j v => v = .named j (naming τ y))
    (Post := fun j a v => a = some (padded g (dealtAt g (naming τ y) links j)) ∧ v = .dealt (dealtAt g (naming τ y) links j))
    (fun j hj s e => (mk _ s).mono fun a s' ⟨_, mv⟩ => ?step5) k₂).bind fun sent s₃ k₃ => ?_
  case step5 =>
    obtain ⟨a, b⟩ := move_of_deal mv e
    exact ⟨⟨a, by rw [show s' = _ from b, update_self]⟩, (show s' = _ from b) ▸ frame (x := naming τ y) inj hj _ _⟩
  exact relayEnd_sure (x := naming τ y) id ok (tw _) inj (fun _ _ => mk _) (fun _ _ => mk _) (fun _ => mk _) k₃

end Net
open Net

theorem stores : Stores := fun G ok O τ run links hon inj sym => by
  rw [Env.Pr, apply_true fun a ha => ?_, ENNReal.toReal_one]
  rw [real, onKeys, ← Env.law_serve, Env.law] at ha
  simp only [Env.random, PMF.pure_bind, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨g, hg⟩ := exists_fits r.2
  have k := ro_fixed _ _ hr hg
  let g' : Fn G (G.Link O) := fun y => if Quiet y.2.2.1 then g ((y.1.1, y.2.2.1), y.2.label) else y.1.2 y.2.label
  have e (c s) : fixed g ((honest c s).via hashed) = fixed g' (honest c s) :=
    fixed_via (fun y => by unfold hashed reach g'; split_ifs <;> rfl) _
  simp only [fixed_map, fixed_serve, e, lawWith_map, PMF.mem_support_map_iff] at k
  obtain ⟨_, ⟨u, hu, rfl⟩, e'⟩ := k
  refine e' ▸ relay_sure ok hon inj (fun y j hj l hl ne k k' w => ?_) u hu
  have q : Quiet s(j, l) := fun i hi => by rcases Sym2.mem_iff.1 hi with rfl | rfl <;> apply hon <;> assumption
  have v (o o' : O) (a a' : Sym2 G.H) (e : o = o') (e' : a = a') :
    (g ((o, a), Plain.label ((τ, y), a, .inl w)) : G.K) = g ((o', a'), Plain.label ((τ, y), a', .inl w)) := by subst e e'; rfl
  exact (if_pos q).trans ((v _ _ s(j, l) s(l, j) (sym j l) Sym2.eq_swap).trans (if_pos (show Quiet s(l, j) from Sym2.eq_swap ▸ q)).symm)

end SeedEngine.Setup.Proof
