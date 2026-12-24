import NunatakCores.Wire.Proof.Send
/-! # Check on hidden keys, and one move of the reduction -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
variable {bad : Γ.Party → R.Keys} {s : Base p Γ} {M : Notes p R}

set_option maxRecDepth 8000 in
theorem sends_step {x : Call p Γ} (h : ¬ Finishes x) (B : Book p Γ) : Leaves (fun o =>
    (∀ j l, sends o.2 x o.1 = some (j, l) → Sent o.2 j l ∧ ∀ a v ψ, l ≠ .release a v ψ) ∧
    ∀ a i v, o.2.opens a p.slots i = some v → B.opens a p.slots i = some v ∨ sends o.2 x o.1 = some (i, .nonce a v)) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : c → Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split; exacts [x ‹_›, y]
  have r {P : Γ.Party → Label p → Prop} {Z : Name → Γ.Party → Told → Prop} : (∀ j l, none = some (j, l) → P j l) ∧
    ∀ a i v, B.opens a p.slots i = some v → B.opens a p.slots i = some v ∨ Z a i v := ⟨nofun, fun _ _ _ => .inl⟩
  have phase (j a st v y) : (B.calls j a st v y).phase j a = some (.after st, v) := (Book.setPhase_phase ..).trans (if_pos ⟨rfl, rfl⟩)
  cases x with
  | key => exact fun _ => r
  | propose | restart => exact r
  | drop => simp only [Book.step]; split <;> exact r
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | finish => exact (h trivial).elim
      | close => exact r
      | join | fail | pass | spoil | round => exact ite (fun _ => r) r
      | nonce | block | enter | showNonce | showBlock | showAttempt => exact ite (fun _ o => by cases o <;> exact r) r
      | hear => simp only [Book.act]; split; exacts [fun _ _ _ _ => r, r]
      | tell =>
        simp only [Book.act]; split
        exacts [ite (fun _ => ⟨nofun, fun a i v => by split_ifs <;> exact .inl⟩) r, r]
      | top i j msg =>
        simp only [Book.act]; split
        · have one : (B.topped j (n, i) msg).tops (n, i) j = some msg := (Book.topped_tops ..).trans (if_pos ⟨rfl, rfl⟩)
          refine ite (fun _ o => ?_) ⟨by rintro _ _ ⟨⟩; exact ⟨one, nofun⟩, fun _ _ _ => .inl⟩
          cases o; exacts [r, ⟨by rintro _ _ ⟨⟩; exact ⟨one, nofun⟩, fun _ _ _ => .inl⟩]
        · exact r
      | openBlock i j b =>
        simp only [Book.act]; split
        next st v _ =>
          have one (c : st = b) (y T o) : let B' : Book p Γ := { B.calls j (n, i) st v y with truth := T }
              (∀ j' l, sends B' (.act n (.openBlock i j b)) (some o) = some (j', l) → Sent B' j' l ∧ ∀ a v ψ, l ≠ .release a v ψ) ∧
              ∀ a l w, B'.opens a p.slots l = some w → B.opens a p.slots l = some w ∨
                sends B' (.act n (.openBlock i j b)) (some o) = some (l, .nonce a w) := by
            refine ⟨fun j' l e => ?_, fun a l w e => .inl ?_⟩
            · simp only [sends, phase, Option.map_some] at e
              cases e; exact ⟨(B.calls_opens j (n, i) st v y (n, i) b j).trans (if_pos ⟨rfl, c.symm, rfl⟩), nofun⟩
            · exact ((B.calls_opens j (n, i) st v y a p.slots l).trans (if_neg fun z => b.2.ne (c.symm.trans z.2.1.symm))).symm.trans e
          exact ite (fun c => ite (fun _ o => by cases o; exacts [r, one c.1 _ _ _]) (one c.1 _ _ _)) r
        next => exact r
      | openNonce i j =>
        simp only [Book.act]; split
        next st v _ =>
          have one (c : st = p.slots) (y T o) : let B' : Book p Γ := { B.calls j (n, i) st v y with truth := T }
              (∀ j' l, sends B' (.act n (.openNonce i j)) (some o) = some (j', l) → Sent B' j' l ∧ ∀ a v ψ, l ≠ .release a v ψ) ∧
              ∀ a l w, B'.opens a p.slots l = some w → B.opens a p.slots l = some w ∨
                sends B' (.act n (.openNonce i j)) (some o) = some (l, .nonce a w) := by
            refine ⟨fun j' l e => ?_, fun a l w e => ?_⟩
            · simp only [sends, phase, Option.map_some] at e
              cases e; exact ⟨(B.calls_opens j (n, i) st v y (n, i) p.slots j).trans (if_pos ⟨rfl, c.symm, rfl⟩), nofun⟩
            · replace e := (B.calls_opens j (n, i) st v y a p.slots l).symm.trans e
              split_ifs at e with z
              · obtain ⟨rfl, -, rfl⟩ := z; cases e; exact .inr (by simp only [sends, phase, Option.map_some])
              · exact .inl e
          exact ite (fun c => ite (fun _ o => by cases o; exacts [r, one c.1 _ _ _]) (one c.1 _ _ _)) r
        next => exact r
    · cases x <;> exact r

theorem keeps_ended (s : Base p Γ) (a j) : Keeps s (ended s.1 a j, s.2) :=
  ⟨⟨fun _ _ => id, fun _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id, fun a' => by
    by_cases e : a' = a
    · subst e; simp only [ended, update_self]; exact Set.subset_insert _ _
    · simp only [ended, update_of_ne e]; exact le_rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
theorem keeps_close (s : Base p Γ) (a j) : Keeps s (s.1.close j a, s.2) :=
  ⟨⟨fun _ _ => id, fun _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id, fun _ => le_rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
theorem waits_some {B : Book p Γ} {a j v} (h : waits B a j = some v) : B.phase j a = some (.after p.slots, v) := by
  unfold waits at h
  split at h
  next e => split_ifs at h with z; cases h; rw [e, z]
  next => cases h
/-- The last act of a signer beside the functionality with no rule. -/
theorem base_finish (f : Fine Q g key s) {n i j v r} (ψ) (hp : s.1.phase j (n, i) = some (.after p.slots, v)) (hr : s.1.At n r)
    (all : ∀ l ∈ Γ.honest r.crew, s.1.opens (n, i) p.slots l = some v) (hk : s.1.key ≠ none) :
    ∃ z, ((∀ l ∈ Γ.honest r.crew, l ∈ (ended s.1 (n, i) j).sent (n, i)) → z = some (s.2.2.draw s.2.1 (n, i)).release) ∧
    ((¬ ∀ l ∈ Γ.honest r.crew, l ∈ (ended s.1 (n, i) j).sent (n, i)) → z = none) ∧ base Q g key (.act n (.finish i j ψ)) s = .pure (if (v.top, v.low, ψ) = s.1.truth (n, i) then
      if Passes p ψ then (some z, ended s.1 (n, i) j, s.2) else (some none, s.1.close j (n, i), s.2) else (none, s)) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  refine ⟨if ∀ l ∈ Γ.honest r.crew, l ∈ (ended s.1 (n, i) j).sent (n, i) then some (s.2.2.draw s.2.1 (n, i)).release else none,
    fun e => if_pos e, fun e => if_neg e, ?_⟩
  simp only [base, whole, Book.step, hk, show s.1.requests[n]? = some r from hr, Book.act, hp, true_and, eq_true all]
  split_ifs with c₁ c₂ c₃ <;> first | rfl | exact absurd c₂ ‹_› | exact absurd c₃ ‹_› | exact absurd ‹_› c₂ | exact absurd ‹_› c₃

variable (C' Q g key bad) in
/-- A move of the reduction beside the functionality with no rule. -/
def relayOn : (x : Bytes ⊕ Move p R) → Base p Γ × Notes p R → PMF (Two (fun _ => Out) Move.Reply x × Base p Γ × Notes p R)
  | .inl x, t => .pure (g x, t)
  | .inr x, t => (fixed (V := fun _ => Out) g ((relay C' Q bad x (t.1.1, t.2)).serve (keeper key) t.1.2)).map
      fun o => (o.1.1, (o.1.2.1, o.2), o.1.2.2)
theorem serve_step {α : Type} (x : Call p Γ) (s : Base p Γ) (c : x.Reply × Book p Γ → Adversary p α) :
    fixed (V := fun _ => Out) g ((Book.step Q x s.1 >>= c).serve (keeper key) s.2) = (base Q g key x s).bind fun o =>
      fixed (V := fun _ => Out) g ((c (o.1, o.2.1)).serve (keeper key) o.2.2) := by
  rw [serve_seq, fixed_seq, base, whole, fixed_fmap, PMF.bind_map]; rfl
theorem serve_draw {α β : Type} (f : α → β) (l : PMF α) (u : Seen p × Vault p) :
    fixed (V := fun _ => Out) g ((f <$> sample l : Adversary p β).serve (keeper key) u) = l.map fun a => (f a, u) := rfl
theorem relay_other {x : Call p Γ} (h : ¬ Finishes x) (N : Named R) (B M) : relay C' Q bad (x, N) (B, M) = Book.step Q x B >>= fun o =>
    (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2 x o.1).elim (.pure (none, M)) fun z => fake C' bad N o.2 M 0 z.1 z.2) := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (h trivial).elim
  | _ => rfl

variable (C' Q g key bad) in
/-- The game with no pads, with the keys in its state. -/
def gapsOn (x : Bytes ⊕ Move p R) (s : (Γ.Party → R.Keys) × Base p Γ × Gaps p R) :
    PMF (Two (fun _ => Out) Move.Reply x × (Γ.Party → R.Keys) × Base p Γ × Gaps p R) :=
  (moveOn Gaps.send Gaps.kept C' Q g key (keys bad s.1) x s.2).map fun r => (r.1, s.1, r.2)
variable (C' key bad) in
def join (t : Base p Γ × Notes p R) (ω : (Γ.Party → R.Keys) × Cells R) : (Γ.Party → R.Keys) × Base p Γ × Gaps p R :=
  (ω.1, t.1, hid C' key (keys bad ω.1) t.1 t.2 ω.2)
def pair (η : PMF (Cells R)) : PMF ((Γ.Party → R.Keys) × Cells R) := (unif _).bind fun k => η.map (k, ·)
theorem mean_pair (η : PMF (Cells R)) (φ) : mean (pair η) φ = mean (unif _) fun k => mean η fun h => φ (k, h) := by
  simp only [pair, mean_bind, mean_map]
/-- A signer that has opened a nonce has sent its tags, and all acts come after the key. -/
def Back (B : Book p Γ) (M : Notes p R) : Prop := ∀ a i v, B.opens a p.slots i = some v → i ∈ M.who (.nonce a v) ∧ B.key ≠ none
variable (Q g key) in
def Good (μ : PMF ((Γ.Party → R.Keys) × Cells R)) (t : Base p Γ × Notes p R) : Prop :=
  ∃ η, μ = pair η ∧ Fresh η t.2 ∧ Fine Q g key t.1 ∧ Noted t.1.1 t.2 ∧ Back t.1.1 t.2

set_option maxRecDepth 8000 in
theorem key_step (x : Call p Γ) (B : Book p Γ) : Leaves (fun o => (B.key ≠ none → o.2.key = B.key ∨ x = .key) ∧
    (o.2.opens ≠ B.opens → B.key ≠ none)) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split <;> assumption
  cases x with
  | key => exact fun _ => ⟨fun _ => .inr rfl, fun h => absurd rfl h⟩
  | propose | restart => exact ⟨fun _ => .inl rfl, fun h => absurd rfl h⟩
  | drop => simp only [Book.step]; split <;> exact ⟨fun _ => .inl rfl, fun h => absurd rfl h⟩
  | act n x =>
    simp only [Book.step]
    split
    next e _ =>
      have r {Z P : Prop} : (B.key ≠ none → B.key = B.key ∨ Z) ∧ (P → B.key ≠ none) := ⟨fun _ => .inl rfl, fun _ => e.trans_ne nofun⟩
      cases x with
      | close => exact r
      | join | fail | pass | spoil | round => exact ite r r
      | nonce | block | enter | showNonce | showBlock | showAttempt => exact ite (fun o => by cases o <;> exact r) r
      | hear => simp only [Book.act]; split; exacts [fun _ _ _ _ => r, r]
      | tell => simp only [Book.act]; split; exacts [ite ⟨fun _ => .inl (by split_ifs <;> rfl), fun _ => e.trans_ne nofun⟩ r, r]
      | top => simp only [Book.act]; split; exacts [ite (fun o => by cases o <;> exact r) r, r]
      | openBlock | openNonce => simp only [Book.act]; split; exacts [ite (ite (fun o => by cases o <;> exact r) r) r, r]
      | finish => simp only [Book.act]; split; exacts [ite (ite (ite (fun o => by cases o <;> exact r) r) r) r, r]
    next => exact ⟨fun _ => .inl rfl, fun h => absurd rfl h⟩
theorem base_key {x : Call p Γ} {o} (h : o ∈ (base Q g key x s).support) {a i v} (e : o.2.1.opens a p.slots i = some v)
    (b : Back s.1 M) : o.2.1.key ≠ none := by
  obtain ⟨k1, k2⟩ := leaves_fixed (leaves_serve (key_step x s.1) _ _) _ _ (mem_base h)
  have k : s.1.key ≠ none := by
    by_cases z : o.2.1.opens = s.1.opens
    exacts [(b a i v (z ▸ e)).2, k2 z]
  rcases k1 k with z | rfl
  · exact z.trans_ne k
  · rw [(PMF.mem_support_pure_iff _ _).1 (show o ∈ (PMF.pure (some key.pub, { s.1 with key := some key.pub }, s.2)).support from h)]; nofun

theorem step_other (G : Given R C' ε) {x : Call p Γ} (h : ¬ Finishes x) (N : Named R) {μ} (good : Good Q g key μ (s, M)) :
    ∃ ν : (x.Reply × Option (Message p R)) × Base p Γ × Notes p R → PMF _, (∀ r ∈ (relayOn C' Q g key bad (.inr (x, N)) (s, M)).support, Good Q g key (ν r) r.2) ∧ ∀ F,
      mean μ (fun ω => mean (gapsOn C' Q g key bad (.inr (x, N)) (join C' key bad (s, M) ω)) F) =
        mean (relayOn C' Q g key bad (.inr (x, N)) (s, M)) fun r => mean (ν r) fun ω => F (r.1, join C' key bad r.2 ω) := by
  obtain ⟨η, rfl, fr, f, n, b⟩ := good
  have e : relayOn C' Q g key bad (.inr (x, N)) (s, M) = (base Q g key x s).bind fun o =>
      ((sends o.2.1 x o.1).elim (.pure (none, M)) fun z => fake C' bad N o.2.1 M 0 z.1 z.2).map fun m => ((o.1, m.1), o.2, m.2) := by
    simp only [relayOn, relay_other h, serve_step, serve_draw, PMF.map_bind, PMF.map_comp, comp_def]
  have one (o : x.Reply × Base p Γ) : ∃ η' : PMF (Cells R), o ∈ (base Q g key x s).support →
      (∀ m ∈ ((sends o.2.1 x o.1).elim (.pure (none, M)) fun z => fake C' bad N o.2.1 M 0 z.1 z.2).support,
        Good Q g key (pair η') (o.2, m.2)) ∧ ∀ k F, mean η (fun h => mean ((sends o.2.1 x o.1).elim (.pure (none, hid C' key (keys bad k) s M h))
          fun z => postOn Gaps.send C' key (keys bad k) N o.2 (hid C' key (keys bad k) s M h) z.1 z.2) F) =
        mean ((sends o.2.1 x o.1).elim (.pure (none, M)) fun z => fake C' bad N o.2.1 M 0 z.1 z.2) fun m =>
          mean η' fun h => F (m.1, hid C' key (keys bad k) o.2 m.2 h) := by
    by_cases ho : o ∈ (base Q g key x s).support
    swap; · exact ⟨η, fun z => absurd z ho⟩
    obtain ⟨f', w⟩ := f.step G.ok ho
    obtain ⟨s1, s2⟩ := leaves_fixed (leaves_serve (sends_step (Q := Q) h s.1) _ _) _ _ (mem_base ho)
    have n' : Noted o.2.1 M := fun l i hi => (n l i hi).grows w.toGrows
    simp only [← hid_keeps f w n]
    rcases z : sends o.2.1 x o.1 with _ | ⟨j, l⟩
    · refine ⟨η, fun _ => ⟨fun m hm => ?_, fun k F => by simp only [Option.elim, mean_pure]⟩⟩
      rw [(PMF.mem_support_pure_iff _ _).1 hm]
      exact ⟨η, rfl, fr, f', n', fun a i v e => ⟨(s2 a i v e).elim (fun e => (b a i v e).1) fun e => by simp [z] at e, base_key ho e b⟩⟩
    · obtain ⟨η', a1, a2⟩ := send_fake (bad := bad) (z := 0) G f' n' fr N (s1 j l z).1 fun a v ψ e => absurd e ((s1 j l z).2 a v ψ)
      refine ⟨η', fun _ => ⟨fun m hm => ?_, fun k => a2 _ fun i hi => if_pos hi⟩⟩
      obtain ⟨b1, b2, b3, b4⟩ := a1 m hm
      refine ⟨η', rfl, b2, f', b1, fun a i v e => ⟨(s2 a i v e).elim (fun e => b4 _ (b a i v e).1) fun e => ?_, base_key ho e b⟩⟩
      rw [z] at e; cases e; exact b3
  choose η' one using one
  refine ⟨fun r => pair (η' (r.1.1, r.2.1)), fun r hr => ?_, fun F => ?_⟩
  · rw [e] at hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (one o ho).1 m hm
  · simp only [e, gapsOn, join, moveOn_other h, otherOn, mean_map, mean_bind, mean_pair]
    simp only [mean_comm η (base Q g key x s)]
    rw [mean_comm]
    refine mean_congr _ fun o ho => ?_
    rw [mean_comm (Option.elim ..)]
    exact mean_congr _ fun k _ => (one o ho).2 k fun m => F ((o.1, m.1), k, o.2, m.2)

set_option maxRecDepth 8000 in
theorem step_finish (G : Given R C' ε) (n i j ψ) (N : Named R) {μ} (good : Good Q g key μ (s, M)) :
    ∃ ν : (Option (Option (Vec 5 ℤ)) × Option (Message p R)) × Base p Γ × Notes p R → PMF _, (∀ r ∈ (relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M)).support, Good Q g key (ν r) r.2) ∧ ∀ F, (∀ r, F r ≤ 1) →
      mean μ (fun ω => mean (gapsOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (join C' key bad (s, M) ω)) F) ≤
        mean (relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M)) (fun r => mean (ν r) fun ω => F (r.1, join C' key bad r.2 ω)) +
          .ofReal ε := by
  have good' := good
  obtain ⟨η, rfl, fr, f, nt, b⟩ := good
  simp only [gapsOn, join, moveOn, finishOn, mean_map]
  rcases w : waits s.1 (n, i) j with _ | v
  · have e : relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M) = .pure ((none, none), s, M) := by
      simp only [relayOn, relay, w]; exact PMF.pure_map ..
    rw [e]
    exact ⟨fun _ => pair η, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact good', fun F _ => by
      simp only [mean_pure]; exact le_self_add⟩
  have hp := waits_some w
  obtain ⟨st, r, hr, -, op, -⟩ := f.inv.sound.phase _ _ _ _ hp
  have hj : j ∈ Γ.honest r.crew := f.inv.sound.honest hr (by rw [st]; nofun)
  have cr : crowd s.1 (.nonce (n, i) v) = _ := crowd_at hr
  have mine (k) : keys bad k j = k j := if_neg (mem_sdiff.1 hj).2
  simp only [show ∀ k h, (hid C' key k s M h).kept (n, i) v j = keptOf key k s M h (n, i) v j from fun _ _ => rfl, keptOf, if_pos (b _ _ _ op).1,
    mine, cr]
  -- The reduction refuses, and Check gives *true* with a small chance.
  have refuse (e : relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M) = .pure ((none, none), s, M))
      {P : (Γ.Party → R.Keys) × Cells R → Prop} [DecidablePred P] (rare : mean (pair η) (fun ω => ind (P ω)) ≤ .ofReal ε)
      {X : (Γ.Party → R.Keys) × Cells R → PMF ((Option (Option (Vec 5 ℤ)) × Option (Message p R)) × Base p Γ × Gaps p R)} :
      ∃ ν : (Option (Option (Vec 5 ℤ)) × Option (Message p R)) × Base p Γ × Notes p R → PMF _, (∀ r ∈ (relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M)).support, Good Q g key (ν r) r.2) ∧
      ∀ F : _ × (Γ.Party → R.Keys) × Base p Γ × Gaps p R → ℝ≥0∞, (∀ r, F r ≤ 1) →
        mean (pair η) (fun ω => mean (if P ω then X ω else .pure ((none, none), s, hid C' key (keys bad ω.1) s M ω.2)) fun a => F (a.1, ω.1, a.2)) ≤
        mean (relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M))
          (fun r => mean (ν r) fun ω => F (r.1, ω.1, r.2.1, hid C' key (keys bad ω.1) r.2.1 r.2.2 ω.2)) + .ofReal ε := by
    rw [e]
    refine ⟨fun _ => pair η, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact good', fun F one => ?_⟩
    rw [mean_pure]
    refine le_trans ?_ (add_le_add le_rfl rare)
    rw [← mean_add]
    refine mean_mono _ fun ω _ => ?_
    split_ifs with z
    · rw [ind_pos z]; exact (mean_le_one _ fun _ => one _).trans le_add_self
    · rw [mean_pure]; exact le_self_add
  have form : relayOn C' Q g key bad (.inr (.act n (.finish i j ψ), N)) (s, M) =
      if Γ.honest r.crew ⊆ M.who (.nonce (n, i) v) ∧ N.reply = (M.excess (.nonce (n, i) v)).2 j then
        (base Q g key (.act n (.finish i j ψ)) s).bind fun o => match o.1 with
          | some z => if Passes p ψ then (fake C' bad N o.2.1 M (z.getD 0) j (.release (n, i) v ψ)).map fun m => ((some none, m.1), o.2, m.2)
            else .pure ((some none, none), o.2, M)
          | none => .pure ((none, none), o.2, M)
      else .pure ((none, none), s, M) := by
    simp only [relayOn, relay, w, show s.1.requests[n]? = some r from hr]
    split_ifs with c₁ c₂
    rotate_left 2
    · exact PMF.pure_map ..
    all_goals
      rw [serve_step, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      obtain ⟨_ | z, o⟩ := o
      · exact PMF.pure_map ..
    · simp only [serve_draw, PMF.map_comp, comp_def]
    · exact PMF.pure_map ..
  by_cases closed : Γ.honest r.crew ⊆ M.who (.nonce (n, i) v)
  swap
  · simp only [if_neg closed]
    refine refuse (by rw [form, if_neg fun c => closed c.1]) ?_
    rw [mean_pair]
    refine mean_le _ fun k _ => ?_
    rw [← fr _ _ (ne_empty_of_mem (b _ _ _ op).1), mean_again]
    refine mean_le _ fun h _ => ?_
    simp only [update_self]
    rw [mean_entry j]
    refine mean_le _ fun y _ => ?_
    simp only [update_self, ← eq_sub_iff_add_eq']
    refine (mean_hit _).trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal G.rings.large))
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  simp only [if_pos closed]
  have all : ∀ l ∈ Γ.honest r.crew, s.1.opens (n, i) p.slots l = some v := fun l hl => nt _ l (closed hl)
  have tr : told s.1 (n, i) _ _ _ = truths key s (n, i) v.chal := f.all_true (a := (n, i)) hr G.ok all
  obtain ⟨z, hz, -, fin⟩ := base_finish f ψ hp hr all (b _ _ _ op).2
  rw [fin, PMF.pure_bind] at form
  by_cases true' : (v.top, v.low, ψ) = s.1.truth (n, i)
  swap
  · refine refuse (by rw [form, if_neg true', ite_self]) ?_
    have ne : told s.1 (n, i) v.top v.low ψ ≠ truths key s (n, i) v.chal := fun e => true' (by
      rw [← tr] at e
      simp only [told, Prod.mk.injEq, sub_left_inj] at e
      rw [bitsOf_injective _ e.1, e.2.1, e.2.2])
    rw [mean_pair]
    simp only [mean_const]
    rw [mean_entry j]
    refine mean_le _ fun y _ => ?_
    simp only [update_self]
    exact le_of_eq_of_le (mean_congr _ fun k _ => ind_congr ⟨fun e => by rw [← e]; abel, fun e => by rw [eq_add_of_sub_eq e]; abel⟩)
      (G.rings.apart _ _ ne (N.reply - (M.excess (.nonce (n, i) v)).2 j))
  rw [← true'] at tr
  rw [if_pos true'] at form
  have pass (k : R.Keys) : N.reply + (R.tag k (truths key s (n, i) v.chal) - (M.excess (.nonce (n, i) v)).2 j) = R.tag k (truths key s (n, i) v.chal) ↔
      N.reply = (M.excess (.nonce (n, i) v)).2 j := by rw [add_sub_left_comm, add_eq_left, sub_eq_zero]
  simp only [tr, pass]
  by_cases reply : N.reply = (M.excess (.nonce (n, i) v)).2 j
  swap
  · exact refuse (P := fun _ => _) (by rw [form, if_neg fun c => reply c.2]) (by simp only [ind_neg reply, mean_const]; exact zero_le)
  rw [if_pos ⟨closed, reply⟩] at form
  simp only [if_pos reply, form]
  by_cases test : Passes p ψ
  · simp only [if_pos test, mean_map]
    have kp := keeps_ended s (n, i) j
    obtain ⟨η', a1, a2⟩ := send_fake (bad := bad) (z := z.getD 0) (j := j) (l := .release (n, i) v ψ) G (f.ended j (n, i))
      (fun l i hi => (nt l i hi).grows kp.toGrows) fr N ⟨by simp [ended], _, (f.inv.sound.opens _ _ _ _ op).1.1⟩
      (by rintro _ _ _ ⟨⟩ e; rw [hz (cr ▸ e)]; rfl)
    refine ⟨fun _ => pair η', fun r hr => ?_, fun F _ => le_add_right (le_of_eq ?_)⟩
    · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨b1, b2, -, b4⟩ := a1 m hm
      exact ⟨η', rfl, b2, f.ended j (n, i), b1, fun a i v e => ⟨b4 _ (b a i v e).1, (b a i v e).2⟩⟩
    · simp only [mean_pair, ← hid_keeps f kp nt]
      rw [mean_comm (fake ..)]
      exact mean_congr _ fun k _ => a2 _ (fun i hi => if_pos hi) fun m => F ((some none, m.1), k, (ended s.1 (n, i) j, s.2), m.2)
  · simp only [if_neg test, mean_pure]
    have kp := keeps_close s (n, i) j
    refine ⟨fun _ => pair η, fun r hr => ?_, fun F _ => le_add_right (le_of_eq (by simp only [hid_keeps f kp nt]))⟩
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨η, rfl, fr, f.close j (n, i), fun l i hi => (nt l i hi).grows kp.toGrows, b⟩
end NunatakCores.Wire
