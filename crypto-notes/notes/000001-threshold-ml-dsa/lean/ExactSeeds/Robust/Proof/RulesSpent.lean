import ExactSeeds.Robust.Proof.Rules
/-! # What is spent stays spent -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (leaves_mono leaves_serve getElem?_set_cases)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

variable (C E) in
/-- A kept part that an honest party has spent on an attempt stays with this attempt, and a run that goes on has not stopped. -/
structure Stays (st : State Γ τ) : Prop where
  owner : ∀ {j} {n : ℕ} {x a y}, j ∉ C → (st.party j).runs[n]? = some x → SpentK x a → PartOf st .kept a y → st.owner y = some a
  live : ∀ {j} {n : ℕ} {x}, (st.party j).runs[n]? = some x → x.live = true → stepAt E x.req x.view ≠ .stop
theorem Stays.step (S : Stays C E st) (K : Core C E st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Next C cap E T st st') :
    Stays C E st' := by
  refine ⟨fun {j n x a y} hj hx s pa => ?_, fun {j n x} hx l => ?_⟩
  · obtain ⟨z, hz, k⟩ := (h.move j).spentK hx s
    have ha : a ∈ z.req.attempts := k.elim (fun ⟨_, _, _, _, k, _⟩ => List.mem_of_getElem? k) fun k => k.2.2.1
    obtain ⟨ps, ia, d⟩ := ((K.runs j).static hz).attempt a ha
    have pa := h.keeps.attempt_back ia pa
    have old : st.owner y = some a :=
      k.elim (fun k => S.owner hj hz k pa) fun k => K.owners.bound hj ((K.runs j).live hz k.1 k.2.1 ha pa)
    rcases h.go_cases with ⟨ow, -⟩ | ⟨b, B, G⟩
    · rw [ow, old]
    · rw [G.owner]; simp only
      rw [if_neg, old]
      intro n
      have nb : Names st b .kept y := ⟨_, reqOf_eq G.may.1, n⟩
      rw [G.party] at hx
      exact (K.runs j).ahead hx s pa
        (G.may.joined.join V hC K.items nb hj (by simp [((K.items j).part d ps pa).1])) G.may.not_going nb
  · rcases (h.move j).runs_back hx with ⟨z, hz, a, b, c⟩ | ⟨r, v, y, -, -, a, b, e⟩ | ⟨r, -, -, -, rfl⟩
    · rw [a, b]; exact S.live hz (c l)
    · rw [a, b]
      intro stop
      rw [e, replyAt_runs', show r.step (E r (v ++ [y]).head?) (v ++ [y]) = .stop from stop] at hx
      rcases getElem?_set_cases hx with ⟨k, -⟩ | ⟨-, rfl⟩
      exacts [k rfl, by simp at l]
    · simp [stepAt, Request.step]
/-- What follows from these facts and the other invariants holds in each state of the game. -/
theorem always_of_stays {P : (H : Bytes → Out) → (Γ : Profile) → (ρ : Rule) → Finset (Fin Γ.N) → Online.Key → State Γ (Held ρ) → Prop}
    (h : ∀ H Γ ρ C pk st, Γ.Valid → #C ≤ Γ.f → Core C (hintOf H pk) st → Stays C (hintOf H pk) st → P H Γ ρ C pk st) : Always P :=
  fun H _ _ C cap _ _ _ B V hC => leaves_mono
    (leaves_serve (I := fun st => Core C (hintOf H _) st ∧ Stays C (hintOf H _) st)
      (fun x st K => leaves_mono (host_next C cap _ _ _ (fun _ => rfl) x st) fun _ e =>
        e.elim (fun e => e ▸ K) fun n => ⟨K.1.step V hC n, K.2.step K.1 V hC n⟩)
      B ⟨.start V hC _, by constructor <;> simp [State.start]⟩)
    fun _ K => h _ _ _ _ _ _ V hC K.1 K.2
/-- A view of three or more replies at which a run has not stopped begins with the replies to Top, Shift and Mark. -/
theorem three_of_not_stop {r : Request Γ} {e v} (h : r.step e v ≠ .stop) (l : ¬ v.length < 3) :
    ∃ w s φ, [.tops w, .shifts s, .marks φ] <+: v := by
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (r := r) (e := e) v
  · simp at l
  · simp at l
  · simp at l
  · exact ⟨w, x, φ, List.prefix_rfl⟩
  · exact ⟨w, x, φ, _, rfl⟩
  · exact ⟨w, x, φ, _, rfl⟩
  · exact (h h').elim
/-- Two members of a list of lists with no name twice are equal or share no name. -/
theorem eq_or_apart {α β : Type} {f : α → β} {L : List (List α)} (h : (L.flatten.map f).Nodup) {l l'} (hl : l ∈ L) (hl' : l' ∈ L) :
    l = l' ∨ ∀ y ∈ l, ∀ y' ∈ l', f y ≠ f y' := by
  induction L with
  | nil => cases hl
  | cons k L ih =>
    rw [List.flatten_cons, List.map_append, List.nodup_append] at h
    have apart {m} (hm : m ∈ L) : ∀ y ∈ k, ∀ y' ∈ m, f y ≠ f y' := fun y hy y' hy' =>
      h.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨m, hm, hy'⟩))
    rcases List.mem_cons.1 hl with rfl | a <;> rcases List.mem_cons.1 hl' with rfl | b
    exacts [.inl rfl, .inr (apart b), .inr fun y hy y' hy' => (apart a y' hy' y hy).symm, ih h.2.1 a b]
theorem spent : Spent := always_of_stays fun _ _ _ _ _ st V hC K S => by
  refine ⟨fun r w s φ a c sn l z B hB p hp => ?_, fun x B hB g l no j hj hc => ?_, fun x y h => ?_,
    fun O O' l l' c c' h h' => ?_⟩
  · obtain ⟨j, hj, hc⟩ := honest_online V hC c
    obtain ⟨x, hx, rfl, pre⟩ := sn j hj hc
    obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
    exact S.owner hc hx ⟨a, w, s, φ, name_of_lt l, pre, z⟩ ⟨_, reqOf_eq hB, by simp [partsOf, Option.mem_def.1 hp]⟩
  · have pa : PartOf st .kept x B.req.attempts[x.2].1 := ⟨_, reqOf_eq hB, by simp [partsOf, l]⟩
    have go : Going st x.1 := ⟨B, hB, g⟩
    refine ⟨?_, ?_, fun z hz a ha => ?_⟩
    · exact Bool.eq_false_iff.2 fun e => no _ (K.owners.bound hc (((K.runs j).ready e).2.1 _ pa))
    · obtain ⟨r, hr, -, al⟩ := K.batches.going go
      rw [reqOf_eq hB] at hr; cases hr
      rcases e : (st.party j).joined x.1 with _ | _ | _
      exacts [(al j hj hc e).elim, rfl, (no _ (K.owners.waits hc e go pa)).elim]
    · obtain ⟨n, hz⟩ := List.getElem?_of_mem hz
      refine or_iff_not_imp_left.2 fun lv => ?_
      have lv : z.live = true := by simpa using lv
      obtain ⟨w, s, φ, pre⟩ := three_of_not_stop (S.live hz lv) fun k =>
        no _ (K.owners.bound hc ((K.runs j).live hz lv k (List.mem_of_getElem? ha) pa))
      refine ⟨φ, ?_, fun e => no _ (S.owner hc hz ⟨a, w, s, φ, ha, pre, e⟩ pa)⟩
      obtain ⟨t, e⟩ := pre
      rw [← e]; rfl
  · obtain ⟨r, v, a, g, k, e, -, hy⟩ := ReadsGate.holds h
    obtain ⟨u, -, sn, sp, -⟩ := K.spends k e
    obtain ⟨_, R⟩ := k.static K.runs
    refine ⟨r.O, R.card, fun j hj hc => ?_⟩
    obtain ⟨z, hz, rfl, pre⟩ := sn j hj hc
    obtain ⟨n, hz⟩ := List.getElem?_of_mem hz
    exact (K.gates j).spent hz ⟨u, g, pre, sp, hy⟩
  · obtain ⟨j, a, b, hc⟩ := honest_meet V hC c c'
    exact eq_or_apart (K.audits j).once (h j a hc) (h' j b hc)
end ExactSeeds.Robust.Proof
