import Ogive.Proof.Three.TidyShapeBase
/-! # Each result of step is one that Next lists -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front AllLive.Proof
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ}

/-- The results of a call. -/
abbrev Ends (v : Way) (a : Rho × Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) (x : Op Γ) (y : Both Γ x.Reply) : Prop := Next v a x₀ β e x y.1 y.2.1 y.2.2
theorem lv_oddly {x : Op Γ} {β' : Books Γ} {e' : Extra Γ} (y : x.Reply) : Leaves (Ends v a x₀ β e x) (oddly β' e' y) := Next.dead fun h => h.1 trivial
variable {i : Γ.Party} {pid d₁ : Hash} {b K : ℕ} {P : Pool Γ} {l : Listed (Ask .three Γ)}
theorem lv_commit (h : β.seat i pid = some P) : Leaves (Ends v a x₀ β e (.commit i pid b K)) (commit v a.2 β e i P pid b K) := by
  have k (x : Hash × Pads Γ) : Leaves (Ends v a x₀ β e (.commit i pid b K)) ((padsOf K x.2).elim (pure (none, β, { e with next := update e.next (i, pid) (b + K) })) fun pad => do
      let y ← each 64 fun t => each 3 fun g => if t.val < K ∧ g ≠ P.p + 1 then drawnOf v a.2 P.S pid P.toss (b + t) g else pure (some 0)
      pure (if ∃ t g, y t g = none then (some none, β, { e with next := update e.next (i, pid) (b + K) }) else
        (some (some (x.1, if v.strings then pad else below K fun t => Γ.ρ.part .three (fun g => (y t g).getD 0) P.p + pad t)),
          { β with sent := update β.sent (i, pid, b) (some (K, x)) }, { e with next := update e.next (i, pid) (b + K) }))) :=
    lv_elim (fun _ => Next.commitNo h (.inl rfl)) fun pad hp => leaves_bind' fun y => leaves_ret' (by
      split_ifs
      exacts [Next.commitNo h (.inr rfl), Next.commit x _ h (by rw [hp]; rfl), Next.commit x _ h (by rw [hp]; rfl)])
  unfold commit
  exact lv_ite (fun _ => leaves_bind' k) fun _ => leaves_bind' k
theorem lv_open {cm sum} (h : β.seat i pid = some P) : Leaves (Ends v a x₀ β e (.open i pid b K cm sum)) («open» v a.2 β e i P pid b K cm sum) :=
  lv_ite (fun s => leaves_bind' fun _ => leaves_bind' fun ct => lv_ite (fun k => leaves_bind' fun y => lv_ite
      (fun c => lv_map _ (lv_mono (lv_complete ..) fun w hw => Next.complete ct y w h s k c hw)) fun c => Next.open ct y h s k c) fun _ => lv_oddly _)
    fun _ => Next.idle rfl
set_option maxRecDepth 4000 in
theorem lv_take {o sd} (h : β.seat i pid = some P) (k : β.opens (i, pid, b) = some o) : Leaves (Ends v a x₀ β e (.take i pid b K sd)) (take β e i P pid b K o sd) :=
  leaves_bind' fun _ => lv_elim (fun _ => Next.takeNo _) fun w _ => lv_ite (fun c => Next.take _ w h k c) fun _ => lv_oddly _
theorem lv_list {r places s t pk} (key : β.key.isSome) (h : β.seat i r.pid = some P) :
    Leaves (Ends v a x₀ β e (.list i r places)) (list v a.2 β e i P s t pk r places) := by
  refine leaves_then (lv_via (lv_naming pk r places) _) fun (mu, d) len => lv_ite (fun same => lv_ite (fun c => leaves_bind' fun _ => ?_) fun c => ?_) fun _ => lv_oddly _
  · refine lv_ite (fun dir => leaves_then (lv_verdicts ..) fun y hy => ?_) fun dir => ?_
    · exact leaves_map' _ fun mine => Next.opening mu d mine y key h len same c (by rw [if_pos dir]; exact hy)
    · exact leaves_map' _ fun mine => Next.opening mu d mine [] key h len same c (by rw [if_neg dir])
  · exact leaves_map' _ fun mine => Next.list mu d mine key h len same c
theorem lv_coin {c} (h : β.at i d₁ = some (l, P)) : Leaves (Ends v a x₀ β e (.coin i d₁ c)) (coin β e i P l.pid d₁ c) :=
  lv_ite (fun k => leaves_map' _ fun _ => by split_ifs; exacts [Next.coin h k, Next.idle rfl])
    fun _ => leaves_bind' fun _ => lv_ite (fun _ => lv_oddly _) fun _ => Next.idle rfl
theorem lv_shows {value} (h : β.at i d₁ = some (l, P)) : Leaves (Ends v a x₀ β e (.shows i d₁ value)) (shows β e i P d₁ l value) :=
  lv_ite (fun _ => leaves_ret' (by split_ifs with k; exacts [Next.shows h k, Next.showsNo h k]))
    fun k => leaves_bind' fun _ => lv_ite (fun _ => lv_oddly _) fun _ => Next.showsNo h fun s => k (by rw [s]; rfl)
theorem lv_own {α : Type} [Zero α] {Q : α → Prop} (p : Fin 3) {x : Fin 3 → Three.Code Γ α} (z : Q 0) (h : ∀ g, Leaves Q (x g)) :
    Leaves (fun y => ∀ g, Q (y g)) (own p x) := lv_each fun g => lv_ite (fun _ => z) fun _ => h g
theorem lv_counts (A r kit places) : Leaves (fun o => ∀ g, o g = below places.length (o g)) (counts A P pid r kit places) :=
  lv_each (P := fun _ y => y = below places.length y) fun _ => lv_ite (fun _ => lv_ite (fun _ => lv_staged ..) fun _ => leaves_ret' (zero_below _)) fun _ => lv_staged ..
theorem stage_map {γ : Type} (f : Scored Γ → γ) {y y' : Scored Γ} (h : f y = f y') (x) (t : ℕ) :
    ((noteStage β i d₁ y).stages x)[t]?.map f = ((noteStage β i d₁ y').stages x)[t]?.map f := by
  simp only [noteStage, ← List.getElem?_map]
  by_cases k : x = (i, d₁)
  · subst k; simp only [update_self, List.map_append, List.map_cons, h]
  · simp only [update_of_ne k]
theorem closes_congr {y y' : Scored Γ} (h : y.rq = y'.rq) (S t rq) : (noteStage β i d₁ y).Closes S d₁ t rq ↔ (noteStage β i d₁ y').Closes S d₁ t rq := by
  unfold Books.Closes; simp only [stage_map (·.rq) h]; rfl
theorem shown_congr {y y' : Scored Γ} (h : y.st.o = y'.st.o) (S t o) : (noteStage β i d₁ y).shown S d₁ t o = (noteStage β i d₁ y').shown S d₁ t o := by
  funext g; unfold Books.shown
  have (x : Option (Scored Γ)) : x.elim 0 (·.st.o g) = (x.map (·.st.o)).elim 0 (· g) := by cases x <;> rfl
  rw [this, this, stage_map (·.st.o) h]
theorem lv_score {r t rq} (h : β.at i d₁ = some (l, P)) : Leaves (Ends v a x₀ β e (.score i d₁ rq)) (score v a.2 β e i P r x₀ t d₁ l rq) := by
  refine leaves_then (lv_via (lv_begin β i d₁ rq) _) fun (coin, d₂, done, pb₀) hb => leaves_bind' fun pb =>
    leaves_then (lv_via (lv_picks a.2 t d₁ l coin done rq.sizes.1) _) fun places hp => ?_
  let y (o : Fin 3 → Counts Γ) (T : Tables Γ) : Scored Γ := ⟨rq, pb, d₂, coin, done + rq.sizes.1, ⟨places, rq.sizes.2, o⟩, T⟩
  have sc (o T) (ho : ∀ g, o g = below places.length (o g)) : Scores β i d₁ l rq done (y o T) := ⟨rfl, hb, rfl, rfl, hp, ho⟩
  let Good (z : Option ((Fin 3 → Counts Γ) × Tables Γ × Books Γ × Extra Γ)) : Prop := ∀ w, z = some w → ∀ o o',
    Next v a x₀ β e (.score i d₁ rq) (places.map (·.1), o, o', w.2.1) w.2.2.1 { w.2.2.2 with kits := update w.2.2.2.kits (i, l.pid) (rq.sizes.2 + places.length) }
  have fin (z) (hz : Good z) : Leaves (Ends v a x₀ β e (.score i d₁ rq)) (z.elim (oddly β e ([], 0)) fun (o, T, β, e) => do
      pure ((places.map (·.1), o P.p + (← run (veils l.pid P d₂ places rq.sizes.2 P.p)), ← run (veils l.pid P d₂ places rq.sizes.2 (P.p + 2)), T), β,
        { e with kits := update e.kits (i, l.pid) (rq.sizes.2 + places.length) })) :=
    lv_elim (fun _ => lv_oddly _) fun z k => leaves_bind' fun _ => leaves_bind' fun _ => hz z k _ _
  refine lv_ite (fun nm => leaves_then (P := Good) ?_ fin) fun nm => leaves_then (P := Good) ?_ fin
  · refine leaves_then (lv_via (lv_counts ..) _) fun o ho => ?_
    have k (more : Counts Γ) (hm : more = below places.length more) : Leaves Good (do
        let o := update o P.p (o P.p + more)
        let T := cut places.length (← sample (unif (Tables Γ)))
        if (noteStage β i d₁ (y o T)).Closes P.S d₁ (β.stages (i, d₁)).length rq then do
          let st : Stage Γ := ⟨places, rq.sizes.2, (noteStage β i d₁ (y o T)).shown P.S d₁ (β.stages (i, d₁)).length o⟩
          let first ← (if v.direct then pure (firstOf ((β.live d₁).getD []) places) else firstBit places.length <$> stagedC places fun m x =>
            verdictOf v a.2 (allOf r x₀) P.S x.2.1 x.2.2.c (if v.bare then sec (.cell (.num d₁ x.1)) else run (F (.number l.pid (rq.sizes.2 + m)))))
          let (d, T') ← run (close (noteStage β i d₁ (y o T)) P l.pid d₁ rq.sizes.1 d₂ st first T)
          pure (if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[(β.stages (i, d₁)).length]?.map (·.st.places) = some places then
            some (o, T', { noteStage β i d₁ (y o T') with closed := update β.closed d₁ (β.closed d₁ ++ [⟨d, st, first⟩]) }, e) else none)
        else pure (some (o, T, noteStage β i d₁ (y o T), e)) : C Γ _) := by
      have ho' (g) : update o P.p (o P.p + more) g = below places.length (update o P.p (o P.p + more) g) := by
        by_cases k : g = P.p
        · subst k; rw [update_self]; exact eq_below.2 fun t ht => by rw [Pi.add_apply, eq_below.1 (ho _) t ht, eq_below.1 hm t ht, add_zero]
        · rw [update_of_ne k]; exact ho g
      refine leaves_bind' fun T => lv_ite (fun c => ?_) fun c z hz _ _ => by cases hz; exact Next.scoreName done _ _ _ nm h (sc _ _ ho') c
      refine leaves_then (P := fun f => v.direct → f = firstOf ((β.live d₁).getD []) places) (lv_ite (fun _ _ => rfl) fun k => lv_all (fun _ k' => (k k').elim) _)
        fun first hf => leaves_bind' fun (d, T') z hz _ _ => ?_
      dsimp only at hz
      split_ifs at hz with k
      · cases hz
        rw [shown_congr (y := y (update o P.p (o P.p + more)) (cut places.length T)) (y' := y (update o P.p (o P.p + more)) T') rfl]
        exact Next.close done (y _ T') _ _ d first nm h (sc _ _ ho')
          ((closes_congr (y := y (update o P.p (o P.p + more)) (cut places.length T)) (y' := y (update o P.p (o P.p + more)) T') rfl ..).1 c) k hf
    exact lv_ite (fun _ => k 0 (zero_below _)) fun _ => leaves_then (lv_stagedC ..) k
  · refine leaves_then (P := fun y => ToldBy β e i d₁ P.p y.1 rq) ?_ fun (told, d₀) ht => leaves_bind' fun d => lv_ite (fun same => leaves_then
      (lv_via (lv_own (Q := fun o => o = below places.length o) P.p (zero_below _) fun g => lv_staged ..) _) fun o ho => ?_) fun _ _ h => nomatch h
    swap
    · have k (T : Tables Γ) : Good (some (o, T, noteStage β i d₁ (y o T),
          { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [⟨coin, told, rq.sizes.1, rq.sizes.2, places, d⟩]) })) := fun z hz _ _ => by
        cases hz; exact Next.scoreDigest done (y o T) told d _ _ nm h (sc _ _ ho) ht same
      exact lv_ite (fun _ => leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' k) fun _ => k _) fun _ => leaves_bind' k
    cases rq with
    | later n kit x =>
      cases h₁ : (β.stages (i, d₁)).getLast? with
      | none => intro y hy; rw [h₁] at hy; cases hy
      | some y =>
        cases h₂ : (e.digs (i, d₁)).getLast? with
        | none => intro y hy ne; exact (ne (List.getLast?_eq_none_iff.1 h₂)).elim
        | some z => exact lv_via (leaves_then (lv_toldOf ..) fun c hc => leaves_bind' fun _ y' hy _ => ⟨c, rfl, by rw [h₁] at hy; cases hy; exact hc⟩) _
    | _ => rfl
theorem releases_congr {y y' : Gave Γ} (h : y.n = y'.n) (h' : y.told = y'.told) (S n c) :
    (noteGave β i d₁ y).Releases S d₁ n c ↔ (noteGave β i d₁ y').Releases S d₁ n c := by
  have k (x) (Q : ℕ → Counts Γ → Prop) : (∃ z ∈ (noteGave β i d₁ y).gave x, Q z.n z.told) ↔ ∃ z ∈ (noteGave β i d₁ y').gave x, Q z.n z.told := by
    by_cases k : x = (i, d₁)
    · subst k; simp [noteGave, h, h']
    · simp only [noteGave, update_of_ne k]
  unfold Books.Releases
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun q => forall_congr' fun _ => and_congr Iff.rfl (k _ fun m x => m = n ∧ x = c.st.o (q + 1))))
theorem lv_lastRelease {r x c pb lb y} {noted : Resp → (Fin 3 → Key) → Books Γ} : Leaves (fun z => ∃ sealed, z.2 = unsealed (noted z.1.1 z.1.2) P d₁ sealed)
    (lastRelease v a.2 β i P pid r x₀ d₁ x c pb lb noted y) :=
  leaves_bind' fun _ => leaves_bind' fun s => leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => ⟨s, rfl⟩
theorem lv_onLabel {r x c pb lb} {noted : Resp → (Fin 3 → Key) → Books Γ} {last : Prop} :
    Leaves (fun z => last ∧ (∃ sealed, z.2 = unsealed (noted z.1.1 z.1.2) P d₁ sealed) ∨ ¬ last ∧ z.2 = noted z.1.1 z.1.2)
      (onLabel v a.2 β i P pid r x₀ d₁ x c pb lb noted last) :=
  lv_ite (fun _ => leaves_bind' fun _ => lv_ite (fun k => lv_mono lv_lastRelease fun _ h => .inl ⟨k, h⟩) fun k => leaves_ret' (.inr ⟨k, rfl⟩))
    fun _ => leaves_bind' fun _ => lv_ite (fun k => leaves_bind' fun _ => lv_ite
        (fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun s => leaves_bind' fun _ => leaves_ret' (.inl ⟨k, s, rfl⟩)) fun _ => leaves_bind' fun s => leaves_bind' fun _ => leaves_ret' (.inl ⟨k, s, rfl⟩))
      fun k => lv_ite (fun _ => leaves_bind' fun _ => leaves_ret' (.inr ⟨k, rfl⟩)) fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_ret' (.inr ⟨k, rfl⟩)
theorem lv_release {r n told} (h : β.at i d₁ = some (l, P)) : Leaves (Ends v a x₀ β e (.release i d₁ n told)) (release v a.2 β e i P r x₀ d₁ l n told) := by
  refine leaves_bind' fun pb => lv_ite (fun nm => leaves_bind' fun y => lv_elim (fun no => Next.releaseName pb _ _ nm h fun c hc => ?_) fun (c, x, pk) yes => ?_)
    fun nm => lv_elim (fun _ => Next.dead fun h => h.2 trivial) fun (y, z, x, pk) yes => ?_
  · have : (β.closed d₁).getLast? = some c := hc.1
    rw [this, Option.bind_some] at no
    cases k : c.st.places[n - 1]? with
    | none => rfl
    | some z => rw [k, Option.map_some, Option.filter_eq_none_iff] at no; exact (no _ rfl (decide_eq_true hc)).elim
  · obtain ⟨yes, rel⟩ := Option.filter_eq_some_iff.1 yes
    obtain ⟨c', -, k⟩ := Option.bind_eq_some_iff.1 yes
    obtain ⟨z, hz, k⟩ := Option.map_eq_some_iff.1 k
    obtain rfl : c' = c := congrArg (·.1) k
    refine leaves_bind' fun lb => lv_map _ (lv_mono lv_lastRelease fun z ⟨s, hs⟩ => ?_)
    show Next v a x₀ β e (.release i d₁ n told) (z.1.1, z.1.2) z.2 _
    rw [hs]
    exact Next.releaseEvent pb _ _ c' s nm h ((releases_congr (y := ⟨n, told, pb, y.1, update y.2 P.p 0⟩) (y' := ⟨n, told, pb, z.1.1, z.1.2⟩) rfl rfl ..).1 (of_decide_eq_true rel)) (by rw [hz]; rfl)
  · obtain ⟨y', hy, k⟩ := Option.bind_eq_some_iff.1 yes
    obtain ⟨z', -, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨_, -, k⟩ := Option.map_eq_some_iff.1 k
    obtain rfl : y' = y := congrArg (·.1) k
    refine leaves_then (lv_via (lv_toldOf ..) _) fun c hc => leaves_bind' fun lb => lv_ite (fun same => lv_map _ (lv_mono lv_onLabel fun z hz => ?_)) fun _ => lv_oddly _
    show Next v a x₀ β e (.release i d₁ n told) (z.1.1, z.1.2) z.2 _
    rcases hz with ⟨k, s, hs⟩ | ⟨k, hs⟩ <;> rw [hs]
    exacts [Next.releaseLast pb _ _ c lb y' s nm h hy hc same k, Next.releaseDigest pb _ _ c lb y' nm h hy hc same k]
set_option maxRecDepth 4000 in
/-- **Each result of step is one that Next lists.** -/
theorem lv_step (v : Way) (a : Rho × Mat) (x₀ : Option Pair) (x : Op Γ) (β : Books Γ) (e : Extra Γ) : Leaves (Ends v a x₀ β e x) (step v a x₀ x β e) := by
  cases x with
  | ora z => exact leaves_map' _ fun y => Next.ora z y
  | deal rest => exact Next.deal rest
  | toss pid S J named => exact leaves_map' _ fun y => Next.toss pid S J named y
  | commit i pid b K => exact lv_elim (fun h => Next.idle ⟨h, rfl⟩) fun P h => lv_commit h
  | «open» i pid b K cm sum => exact lv_elim (fun _ => Next.idle rfl) fun P h => lv_open h
  | take i pid b K sd =>
    simp only [step]
    cases hs : β.seat i pid with
    | none => exact Next.idle rfl
    | some P => cases ho : β.opens (i, pid, b) with
      | none => exact Next.idle rfl
      | some o => exact lv_take hs ho
  | name r places => exact leaves_map' _ fun _ => Next.idle trivial
  | list i r places =>
    simp only [step]
    cases hk : β.key with
    | none => exact Next.idle (Or.inl hk)
    | some key => cases hs : β.seat i r.pid with
      | none => exact Next.idle (Or.inr hs)
      | some P => exact lv_list (by rw [hk]; rfl) hs
  | coin i d₁ c => exact lv_elim (fun _ => Next.idle rfl) fun (l, P) h => lv_coin h
  | score i d₁ rq =>
    simp only [step]
    cases hk : β.key with
    | none => exact Next.idle (Or.inl hk)
    | some key => cases hs : β.at i d₁ with
      | none => exact Next.idle (Or.inr hs)
      | some y => exact lv_score hs
  | release i d₁ n told =>
    simp only [step]
    cases hk : β.key with
    | none => exact Next.idle (Or.inl hk)
    | some key => cases hs : β.at i d₁ with
      | none => exact Next.idle (Or.inr hs)
      | some y => exact lv_release hs
  | shows i d₁ value => exact lv_elim (fun h => Next.idle ⟨h, rfl⟩) fun (l, P) h => lv_shows h
/-- A fine result of answer comes from a fine state and a call that passed the checks. -/
theorem lv_answer (v : Way) (a : Rho × Mat) (x₀ : Option Pair) (x : Op Γ) (β : Books Γ) (e : Extra Γ) :
    Leaves (fun y => y.2.2.Fine → e.Fine ∧ Allowed β e v.level x ∧ Ends v a x₀ β e x y) (answer v a x₀ x β e) :=
  lv_ite (fun k h => (k.elim h.1 h.2).elim) fun k => lv_ite (fun al => lv_mono (lv_step ..) fun _ h _ => ⟨not_or.1 k, al, h⟩) fun _ h => (h.2 trivial).elim
theorem answer_dead (v : Way) (a : Rho × Mat) (x₀ : Option Pair) (x : Op Γ) (β : Books Γ) {e : Extra Γ} (h : ¬ e.Fine) : answer v a x₀ x β e = pure (junk x, β, e) :=
  if_pos (by by_contra k; exact h (not_or.1 k))
end Ogive.Three.Proof
