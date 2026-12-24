import Refine.Freshet.Proof.Carry.Met.Seen
import Refine.Freshet.Proof.Carry.Met.Forms
/-! # Each mark that the reduction notes is a value of the tables -/
noncomputable section
namespace Refine.Freshet.Whole.Met
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Laying (bind_ok bytesG_length vouch_ok keys_length)

omit [Lock] in
theorem mark_ok {l l' : List Bytes} {p : ℕ} {v : Bytes} (h : mark l p v = .ok l') :
    (l[p]! = zeros 64 ∨ l[p]! = v) ∧ l'[p]! = v ∧ ∀ u ≠ p, l'[u]! = l[u]! := by
  unfold mark at h
  split_ifs at h with c
  cases h
  have c : l[p]! = zeros 64 ∨ l[p]! = v := by tauto
  refine ⟨c, ?_, fun u hu => by simp [List.getElem?_set_ne hu.symm]⟩
  by_cases hp : p < l.length
  · simp [hp]
  · rw [List.set_eq_of_length_le (by omega)]
    refine c.resolve_left ?_
    rw [getElem!_neg l p hp]; exact fun e => by cases e

/-! ## The invariant -/

abbrev Sent := Bool → ℕ → Option (Bytes × Bytes × Bytes)
/-- The vote is plain, or has its value in the table. -/
def Known (S : Seen Y) (tab : Bytes) (b : Bool) (u : Bytes × Bytes × Bytes) : Prop := u = ([], plain, []) ∨ Tied S tab b u.1 u.2.1
/-- Only a voter has sent votes. Each is plain or has its value in the table, and its mark stands unless the value is zero. -/
def Marked (S : Seen Y) (x : Local) (sent : Sent) : Prop := ∀ b p, ∀ u ∈ sent b p, x = .gone ∨ ∃ τ h, x = .voter τ h ∧
  (u.2.1 = zeros 64 ∨ (if b then h.second else h.first)[p]! = u.2.1) ∧ Known S τ.tab b u
/-- A meeting shows a collision or a mark of zeros or ones, and each vouch names the digest of a table of its session. -/
def Base (t : Kept Y) (S : Seen Y) : Prop :=
  (t.met → Collide S ∨ Odd S) ∧ ∀ e ∈ t.vouched, Tabbed S e.1 (e.2.2.take 64)
variable {S S' : Seen Y} {t : Kept Y} {x : Local} {sent : Sent} {τ : Table} {h : Holding}
theorem Marked.mono (m : Marked S x sent) (g : Grown S S') : Marked S' x sent := fun b p u hu =>
  (m b p u hu).imp_right fun ⟨τ, h, e, old, tied⟩ => ⟨τ, h, e, old, tied.imp_right (·.mono g)⟩
theorem Base.mono (m : Base t S) (g : Grown S S') : Base t S' :=
  ⟨fun c => (m.1 c).imp (·.mono g) (·.mono g), fun e he => (m.2 e he).mono g⟩
theorem Marked.gone : Marked S .gone sent := fun _ _ _ _ => .inl rfl
theorem Marked.quiet (m : Marked S x sent) (hx : x ≠ .gone ∧ ∀ τ h, x ≠ .voter τ h) (x' : Local) : Marked S' x' sent := fun b p u hu =>
  ((m b p u hu).elim hx.1 fun ⟨τ, h, e, _⟩ => hx.2 τ h e).elim
theorem Marked.voter (m : Marked S (.voter τ h) sent) {b p u} (hu : u ∈ sent b p) :
    (u.2.1 = zeros 64 ∨ (if b then h.second else h.first)[p]! = u.2.1) ∧ Known S τ.tab b u := by
  obtain e | ⟨_, _, e, r⟩ := m b p u hu <;> cases e
  exact r
theorem Marked.mark (m : Marked S (.voter τ h) sent) {b : Bool} {p v l} (e : mark (if b then h.second else h.first) p v = .ok l) :
    Marked S (.voter τ (if b then { h with second := l } else { h with first := l })) sent := fun b' p' u hu => by
  obtain ⟨old, new, rest⟩ := mark_ok e
  obtain ⟨was, tied⟩ := m.voter hu
  refine .inr ⟨_, _, rfl, ?_, tied⟩
  cases b <;> cases b' <;> first | exact was | skip
  all_goals
    by_cases hp : p' = p
    · subst hp; grind
    · exact was.imp_right (rest p' hp).trans
theorem Marked.send (m : Marked S (.voter τ h) sent) {b : Bool} {p M v vote} (e : (if b then h.second else h.first)[p]! = v)
    (tied : Known S τ.tab b (M, v, vote)) : Marked S (.voter τ h) (update sent b (update (sent b) p (some (M, v, vote)))) := fun b' p' u hu => by
  by_cases hb : b' = b
  · subst hb
    by_cases hp : p' = p
    · subst hp
      obtain rfl : (M, v, vote) = u := by simpa using hu
      exact .inr ⟨_, _, rfl, .inr e, tied⟩
    · exact m b' p' u (by simpa [update_of_ne hp] using hu)
  · exact m b' p' u (by simpa [update_of_ne hb] using hu)

variable (κ : Fin Y.U) (l : Party Y) (t)
/-- What a call of party l in session κ leaves. -/
structure Post (r : Served Y) (S : Seen Y) : Prop where
  (formed : Formed κ r.1) (marked : Marked S r.1 (r.2.2.2.2.sent κ l)) (base : Base r.2.2.2.2 S)
  (others : ∀ κ' l', κ' ≠ κ ∨ l' ≠ l → r.2.2.2.2.sent κ' l' = t.sent κ' l')
/-- A call before the vouch leaves votes, meetings and vouches as they are. -/
def Early (r : Served Y) (_ : Seen Y) : Prop :=
  Formed κ r.1 ∧ r.2.2.2.2.sent = t.sent ∧ r.2.2.2.2.met = t.met ∧ r.2.2.2.2.vouched = t.vouched
variable {κ l t} {a : Rho × Mat} {k : Pairs Y} {g : Group} {R : Fresh Y}
theorem Post.plain {y : Local × Told} (f : Formed κ y.1) (m : Marked S y.1 (t.sent κ l)) (b : Base t S) : Post t κ l (plainly y t) S :=
  ⟨f, m, b, fun _ _ _ => rfl⟩
theorem Post.meet (b : Base t S) (c : Collide S ∨ Odd S) : Post t κ l (plainly (.gone, none) { t with met := True }) S :=
  ⟨trivial, .gone, ⟨fun _ => c, b.2⟩, fun _ _ _ => rfl⟩
theorem Early.plain {y : Local × Told} (f : Formed κ y.1) : Early t κ (plainly y t) S := ⟨f, rfl, rfl, rfl⟩

/-! ## Votes -/

theorem cast_post (f : Formed κ (.voter τ h)) (m : Marked S (.voter τ h) (t.sent κ l)) (b : Base t S) {final p M v first}
    (tied : Tied S τ.tab final M v) : Goes a k (cast g κ l t τ h final p M v first) S (Post t κ l) := by
  unfold Whole.cast
  split
  · exact .pure (.plain f m b)
  · rename_i marks e
    dsimp only
    split
    · rename_i u hu
      refine .pure ?_
      by_cases same : (u.1, u.2.1) = (M, v)
      · rw [if_pos same]; exact .plain f (m.mark e) b
      · rw [if_neg same]
        obtain ⟨old, was⟩ := m.voter hu
        by_cases zero : u.2.1 = zeros 64
        · exact .meet b (.inr (.inl (zero ▸ (was.resolve_left fun q => by rw [q] at zero; exact absurd zero (by decide)).named)))
        · have ev : u.2.1 = v := by have := (mark_ok e).1; grind
          rcases was with rfl | was
          · exact .meet b (.inr (.inr ((show plain = v from ev) ▸ tied.named)))
          · exact .meet b (.inl (was.collide (ev ▸ tied) fun q => same (by rw [q, ev])))
    · refine .map (.any fun w S' gr => ⟨f, ?_, b.mono gr, fun κ' l' ne => ?_⟩)
      · simp only [plainly, update_self]
        exact ((m.mono gr).mark e).send (by cases final <;> exact (mark_ok e).2.1) (.inr (tied.mono gr))
      · simp only [plainly]
        by_cases c : κ' = κ
        · subst c; rw [update_self, update_of_ne (ne.resolve_left (· rfl))]
        · rw [update_of_ne c]
theorem notarizes_post (f : Formed κ (.voter τ h)) (m : Marked S (.voter τ h) (t.sent κ l)) (b : Base t S) (M) :
    Goes a k (notarizes g κ l t τ h M) S (Post t κ l) := by
  unfold notarizes
  split
  · exact .pure (.plain f m b)
  · refine .fetch_then (by simp [Callable]) fun T S₁ g₁ e _ => .skip fun T' S₂ g₂ => ?_
    exact cast_post f (m.mono (g₁.trans g₂)) (b.mono (g₁.trans g₂))
      ⟨_, _, g₂ _ _ (e _ List.mem_cons_self), rfl, .replicate 114 0, by simp, rfl⟩
theorem checkClaim_ok {O s m M b o} (h : checkClaim O s m M b = .ok o) : o.message = M ∧ o.salt.length = 48 := by
  unfold checkClaim at h
  split at h
  · cases h
  obtain ⟨c, e, h⟩ := bind_ok h
  unfold readClaim at e
  split at e
  · cases e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  dsimp only at h
  split at h
  · cases h
  split at h <;> cases h
  exact ⟨rfl, bytesG_length ..⟩
theorem challenge_ok (ok : Y.Ok) (f : Formed κ (.voter τ h)) {O} {o : Spec.Opened} {ch} (e : o.challenge O τ = .ok ch) :
    ch.mu = take 64 (O.h (take 64 (O.h (τ.terms.keyFor (Y.view o.message))) ++ Nilas.formatted [] (o.salt ++ o.message))) := by
  unfold Spec.Opened.challenge at e
  split at e
  · cases e
  obtain ⟨p, hp, e⟩ := bind_ok e
  cases e
  obtain ⟨v, hv, hp⟩ := bind_ok hp
  obtain ⟨p', hp', hp⟩ := bind_ok hp
  obtain rfl : p' = p := by split at hp <;> cases hp; rfl
  obtain ⟨keys, f⟩ := f
  rw [f] at hv hp'
  rw [view_eq ok hv hp']
theorem finalizes_post (ok : Y.Ok) (f : Formed κ (.voter τ h)) (m : Marked S (.voter τ h) (t.sent κ l)) (b : Base t S) (M x) :
    Goes a k (finalizes g κ l t τ h M x) S (Post t κ l) := by
  unfold finalizes
  refine .skip fun T₁ S₁ g₁ => .skip fun T₂ S₂ g₂ => ?_
  have g₂ := g₁.trans g₂
  split
  · exact .pure (.plain f (m.mono g₂) (b.mono g₂))
  rename_i o ho
  dsimp only
  split
  · exact .pure ⟨trivial, .gone, b.mono g₂, fun _ _ _ => rfl⟩
  refine .fetch_then (by simp [Callable]) fun T₃ S₃ g₃ e₃ _ => .fetch_then (by simp [Callable]) fun T₄ S₄ g₄ e₄ o₄ =>
    .fetch_then (by simp [Callable]) fun T₅ S₅ g₅ _ o₅ => .fetch_then (by simp [Callable]) fun T₆ S₆ g₆ _ o₆ => ?_
  have gr := g₂.trans (g₃.trans (g₄.trans (g₅.trans g₆)))
  split
  · exact .pure (.plain f (m.mono gr) (b.mono gr))
  rename_i ch hc
  refine cast_post f (m.mono gr) (b.mono gr) ?_
  obtain ⟨rfl, ls⟩ := checkClaim_ok ho
  have keep {z} (e : S₄ z = some (T₄ z)) : T₆ z = T₄ z := by
    have := o₅ z (.inl e)
    rw [o₆ z (.inl (this ▸ g₅ _ _ e)), this]
  have e₃ := e₃ _ List.mem_cons_self
  have e₄ := e₄ _ List.mem_cons_self
  have p₄ := o₄ _ (.inl e₃)
  refine ⟨_, _, g₆ _ _ (g₅ _ _ e₄), ?_, take 64 (T₃ (.h (τ.terms.keyFor (Y.view o.message))) : Out) ++ ([0, 0] ++ o.salt),
    by rw [List.length_append, length_take (by norm_num), List.length_append, ls]; rfl, by rw [if_pos rfl, List.append_assoc]; rfl⟩
  rw [challenge_ok ok f hc]
  show Sum.inl _ = Sum.inl (take 64 (T₆ (.h (take 64 (T₆ (.h _)) ++ _))))
  rw [keep ((g₄ _ _ e₃).trans (congrArg some p₄.symm)), p₄, keep e₄]

/-! ## The vouch -/

theorem keys_eq {O O' : Oracles} {x : Prepare.Opened} {req keys : Bytes} (hg : g.s = Y.s) (π : Planned (Y := Y) x.plan x.digest)
    (hO : ∀ sid i b op, commit O sid i b op = commit O' sid i b op) (e : x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys) :
    keys = (List.ofFn fun c => (PK.of g.a (keyVectors (Y := Y) O' x req c)).encode).flatten := by
  unfold Plan.keys at e
  dsimp only at e
  split at e <;> cases e
  rw [π.1, π.2.1, List.ofFn_eq_map, ← List.flatMap_def, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun c _ => congrArg (fun v => (PK.of g.a (_ - v)).encode) (Finset.sum_congr rfl fun j hj => ?_)
  have hj := Finset.mem_range.1 hj
  rw [hO, Nat.mul_add_mod_of_lt hj, show (c.val * (Y.s.f + 1) + j) / (Y.s.f + 1) = c from
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)]
theorem step_vouch {O sh me seed lasting} {x : Prepare.Opened} {req columns}
    (e : (step O g sh me seed lasting (.opened x) (.vouch req columns)).1 = .voter τ h) :
    ∃ z, x.vouch O g (bytes req.val) (owned columns.val) seed lasting = .ok z ∧ z.table = τ := by
  revert e
  refine next_fst (P := fun y => y = .voter τ h → _) nofun fun y hr e => ?_
  obtain ⟨z, e₁, e₂⟩ := bind_ok hr
  obtain rfl : z = y.1 := by revert e₂; cases load z.table z.holding <;> intro e' <;> cases e'; rfl
  exact ⟨_, e₁, (Local.voter.inj e).1⟩
theorem vouches_post (ok : Y.Ok) (hg : g.s = Y.s) {x : Prepare.Opened} (f : Formed κ (.opened x)) (m : Marked S (.opened x) (t.sent κ l))
    (b : Base t S) (req columns) :
    Goes a k (vouches g κ l R t x (.vouch req columns) (bytes req.val) (owned columns.val)) S (Post t κ l) := by
  have m {S' x'} : Marked S' x' (t.sent κ l) := m.quiet ⟨nofun, nofun⟩ x'
  unfold vouches
  dsimp only
  split
  swap; · exact .pure (.plain trivial m b)
  rename_i π _
  refine .skip fun T₁ S₁ g₁ => .fetch_then (by simp [Callable]) fun T₂ S₂ g₂ e₂ o₂ => .fetch_then (by simp [Callable]) fun T₃ S₃ g₃ e₃ o₃ => ?_
  have gr := g₁.trans (g₂.trans g₃)
  have fy {O} : Formed κ (under g κ l R O (.opened x) (.vouch req columns)).1 := step_formed ok O hg _ _ _ _ f
  split
  swap; · exact .pure (.plain fy m (b.mono gr))
  rename_i τ h hy
  have tab : Tabbed S₃ κ τ.tab := by
    refine ⟨π, _, _, _, _, _, g₃ _ _ (e₂ _ List.mem_cons_self), e₃ _ List.mem_cons_self, ?_⟩
    obtain ⟨z, e, rfl⟩ := step_vouch hy
    obtain ⟨keys, -, -, hk, ht, -⟩ := vouch_ok e
    rw [f.1, f.2.1, (shape_eq ok κ).2.2] at ht
    rw [(table_read ok hg f.2.2.2 (f.2.2.1 ▸ keys_length hk) ht).2, tabled_table fun _ _ => pad_label, f.1,
      keys_eq hg f.2 (tabled_commit (T' := T₁) (pd' := 0) (k' := fun _ _ => none) (fun _ _ => pad_label) nofun fun e op =>
        (o₃ _ (.inr (by simp))).trans (o₂ _ (.inr (by simp)))) hk]
  refine .ite (fun ⟨e, he, ne, same⟩ => .pure (.meet (b.mono gr) (.inl ((((b.mono gr).2 e he).collide (same ▸ tab) ne))))) fun _ => ?_
  refine .skip fun _ S₄ g₄ => .skip fun _ S₅ g₅ => ?_
  have fin {S₆} (g₆ : Grown S₅ S₆) {y r keys rows} (fy : Formed κ y) : Goes a k (each Y.K (fun c => discard (ask κ l (.vouch c))) >>= fun _ =>
      pure (y, r, none, 0, { t with keys := keys, vouched := (κ, l, τ.tab ++ τ.terms.bytes) :: t.vouched, rows := rows })) S₆ (Post t κ l) := by
    refine .skip fun _ S₇ g₇ => .pure ⟨fy, m, ?_, fun _ _ _ => rfl⟩
    have g₇ := g₄.trans (g₅.trans (g₆.trans g₇))
    have b := b.mono (gr.trans g₇)
    refine ⟨b.1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨_, _, _, _, _, _, p, q, r⟩ := tab.mono g₇
      exact ⟨_, _, _, _, _, _, p, q, (List.take_left' (by rw [r, List.length_ofFn])).trans r⟩
    · exact b.2 e he
  split
  · exact .skip fun _ _ g₆ => fin g₆ fy
  · exact fin (fun _ _ e => e) fy

end Refine.Freshet.Whole.Met
