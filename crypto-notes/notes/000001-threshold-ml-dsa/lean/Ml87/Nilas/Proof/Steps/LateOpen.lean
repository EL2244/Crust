import Ml87.Nilas.Proof.Steps.LateMake
-- A copy of `Nilas.Proof.Steps.LateOpen` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Open and Reveal -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r r' : Run I.PK P.b} {ρ : Type}

theorem held_same (hr : s.2.runs ℓ = some r) : s.put ℓ r = s := by rw [Held.put, ← hr, update_eq_self]
theorem desk_same (hr : d.g.runs ℓ = some r) : d.put ℓ r = d := by rw [Desk.put, ← hr, update_eq_self]
/-- If one record refuses, so does the other, for the same reason. -/
theorem refused {α : Type} {x : Except Abort α} {e} {z : α} (h : x.map (fun _ => z) = (Except.error e : Except Abort α).map fun _ => z) :
    x = .error e := by cases x <;> cases h; rfl
theorem follows_shown {a G} {p : PMF ((Seed × Held P I) × VBox P U)} {p' : PMF ((Seed × Desk P I) × CoreState P)}
    {M} (h : Tracks M (fun y => y.2.lost) p p') (m : ∀ y y', M y y' → Along g (Exposed G) u a G y y') :
    Follows g u a (p.map fun y => ((Except.ok (ε := Abort) y.1.1, y.1.2), y.2)) (p'.map fun y => ((.ok y.1.1, y.1.2), y.2)) :=
  h.map _ _ (fun y y' k => .inr (let z := (m y y' k).matched; ⟨congrArg Except.ok z.1, z.2⟩)) fun _ b => .inl b

theorem follows_open (h : Match g (Exposed s.2) u s c d st) (ℓ S ds salt sum terms) :
    Follows g u s.1.1 (left g u (boxHost P I U (.open ℓ S ds salt sum terms) s) c)
      (right' g (coreHost P I U u s.1.1 (.open ℓ S ds salt sum terms) d) (s.1.1, st)) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.same
  simp only [boxHost, coreHost]
  cases hr : s.2.runs ℓ with
  | none => rw [h.none hr]; exact follows_pure rfl h
  | some r =>
  obtain ⟨r', hr', w⟩ := h.pair hr
  rw [hr']
  dsimp only
  have wp : r'.p = r.p := (congrArg Run.p w :)
  by_cases hp : r.p ∈ s.2.corrupt
  · rw [if_pos hp, if_pos (by rw [e2, wp]; exact hp)]; exact follows_pure rfl h
  obtain ⟨L, el, -⟩ := left_eval g u (noDraw_open S ds salt sum terms r) c
  rw [if_neg hp, if_neg (by rw [e2, wp]; exact hp), left_bind, el, PMF.pure_bind, Plan.right_bind, right_via,
    fixed_eval _ (noDraw_open S ds salt sum terms r'), PMF.pure_map, PMF.pure_bind, h.cells]
  have same := (both (o := seen g c.cells) (m := id) (open_wipe S ds salt sum terms) w).1
  have kp := leaves_fixed (seen g c.cells) (keeps_open S ds salt sum terms r) _
    (by rw [fixed_eval _ (noDraw_open S ds salt sum terms r), PMF.mem_support_pure_iff])
  rcases eval_open (seen g c.cells) S ds salt sum terms r with ⟨e, he⟩ | ⟨ho, set, len, own, he⟩ <;>
    rcases eval_open (seen g c.cells) S ds salt sum terms r' with ⟨e', he'⟩ | ⟨ho', -, -, -, he'⟩ <;>
    rw [he, he'] at same <;> rw [he, he'] <;> cases same
  · dsimp only; rw [held_same hr, desk_same hr']; exact follows_pure rfl (h.flag L)
  rw [he] at kp
  obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
  obtain ⟨N, en, n1, n2⟩ := left_notes g u (.share r.h) S ds { c with lost := L }
  dsimp only
  rw [left_bind, en, PMF.pure_bind, left_map]
  by_cases mine : ℓ = u
  swap
  · rw [if_pos mine, Plan.right_bind, Plan.right_pure, PMF.pure_bind, Plan.right_map]
    exact follows_shown (other_showShare (h.note n1 L) mine hr hr' ho' (not_exposed hr hp 0) _ (kp.2 (h.good ℓ r hr).2)
      (fun _ _ => rfl) (.inl (Option.some_ne_none _))) fun _ _ k => k
  subst mine
  obtain ⟨D, msgs, lv⟩ := (h.note n1 L).live r hr
  obtain ⟨⟨hd, eh, made⟩, t0, k0⟩ := lv.closed ho
  have key (ρ off) : right' g (core P I (.key ρ off)) (s.1.1, st) = P.share.map fun w => (some (image s.1.1.2 (rotP ρ w) + off),
      s.1.1, { st with s := w, t := some (image s.1.1.2 (rotP ρ w) + off), r := ρ }) := by
    rw [right_core, coreStep, fixed_map, lateStep, if_pos t0, fixed_bind]
    simp only [ShortLived.step, t0, fixed_pure]
    rw [show fixed (hashAt g) (sample (signer P).share : Prg _) = P.share from PMF.bind_pure _]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun w => PMF.pure_map ..))
  simp only [ne_eq, not_true_eq_false, if_false, showShareBox, showShare, left_bind, left_show g ℓ eh made, Plan.right_bind,
    Plan.right_map, right_othersShare, key, right_sample, PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.pure_map,
    PMF.pure_bind, comp_def, left_pure, Plan.right_pure, Option.getD_some]
  have none' (n e) (c : r.nonces n = some e) : False := by
    obtain ⟨-, o, c', -⟩ := lv.nonces n e c
    rw [ho] at c'; cases c'
  refine .bind _ fun x _ => .bind _ fun n _ => .pure ⟨rfl, rfl, rfl, (h.note n1 L).put (log := s.2.log) (next := s.2.next)
    (fun _ c => by cases hr.symm.trans c; exact ⟨rfl, le_rfl⟩) ⟨(h.good ℓ r hr).1, le_rfl, kp.2 (h.good ℓ r hr).2⟩ (h.below ℓ r hr)
    ?_ (by rw [← e3, ← e4]; rfl) (by rw [cells_share, h.cells, add_sub_cancel_right, image_rotP, rot_neg_rot]) (grows_show (handle_eq.1 eh).1 _ _ rfl ⟨rfl, rfl⟩)
    (fun _ m => .inl m) written_show (fun _ _ _ e => .inl e) (fun y dg pd' m => ?_) (fun _ => le_rfl) exposed_put
    (fun c => absurd rfl c) fun _ => ⟨D, msgs, fun e => (nomatch e), fun o e => ?_, fun n e c => (none' n e c).elim,
      fun n _ e _ c => (none' n e c).elim, lv.unused, lv.light, lv.ledger, lv.early, fun v hv => ?_⟩⟩
  · generalize (some _ : Option Opened) = k
    exact (congrArg (fun z : Run I.PK P.b => ({ z with opened := k } : Run I.PK P.b)) w :)
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inl m
  · cases e
    refine ⟨own, rfl, rfl, n2, d.body ℓ - image s.1.1.2 x, .head _, ?_, fun t c => by rw [k0] at c; cases c⟩
    refine Eq.trans ?_ (congrArg some (keyOf_same (d := d) (c := { c with noted := N }) n2 fun _ _ => rfl)).symm
    dsimp only [keyOf, Run.place]
    rw [image_rotP, rot_sub]
    exact congrArg some (by abel)
  · simp [Run.vouch, k0] at hv

theorem follows_reveal (h : Match g (Exposed s.2) u s c d st) (ℓ n salt ds sum ctx M) :
    Follows g u s.1.1 (left g u (boxHost P I U (.reveal ℓ n salt ds sum ctx M) s) c)
      (right' g (coreHost P I U u s.1.1 (.reveal ℓ n salt ds sum ctx M) d) (s.1.1, st)) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.same
  simp only [boxHost, coreHost]
  cases hr : s.2.runs ℓ with
  | none => rw [h.none hr]; exact follows_pure rfl h
  | some r =>
  obtain ⟨r', hr', w⟩ := h.pair hr
  rw [hr']
  dsimp only
  have wp : r'.p = r.p := (congrArg Run.p w :)
  by_cases hp : r.p ∈ s.2.corrupt
  · rw [if_pos hp, if_pos (by rw [e2, wp]; exact hp)]; exact follows_pure rfl h
  obtain ⟨L, el, -⟩ := left_eval g u (noDraw_reveal (a := s.1.1) n salt ds sum ctx M r) c
  rw [if_neg hp, if_neg (by rw [e2, wp]; exact hp), left_bind, el, PMF.pure_bind, Plan.right_bind, right_via,
    fixed_eval _ (noDraw_reveal n salt ds sum ctx M r'), PMF.pure_map, PMF.pure_bind, h.cells]
  have same := (both (o := seen g c.cells) (m := id) (reveal_wipe (a := s.1.1) n salt ds sum ctx M) w).1
  rcases eval_reveal (a := s.1.1) (seen g c.cells) n salt ds sum ctx M r with ⟨e, he⟩ |
      ⟨o, t, e, ho, ht, hn, len, free, own, lt, he⟩ <;>
    rcases eval_reveal (a := s.1.1) (seen g c.cells) n salt ds sum ctx M r' with ⟨e', he'⟩ |
      ⟨o', t', e', ho', ht', hn', -, free', -, -, he'⟩ <;> rw [he, he'] at same <;> rw [he, he'] <;> cases same
  · dsimp only; rw [held_same hr, desk_same hr']; exact follows_pure rfl (h.flag L)
  obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have cm : e.cm = e'.cm := by
    have := hns n
    rw [hn, show ns n = some e' from hn'] at this
    exact (congrArg Nonce.cm (Option.some.inj this)).symm
  obtain ⟨N, en, n1, n2⟩ := left_notes g u (.nonce o.kid) o.S ds { c with lost := L }
  have vouch : r.vouch s.1.1 = some ⟨r.h, o.S, PK.of s.1.1 t, o.terms⟩ := by simp only [Run.vouch, ho, ht]
  by_cases mine : ℓ = u
  swap
  · have k := other_showNonce (X' := Exposed s.2) (h.note n1 L) mine hr hr' ho' hn' free' (not_exposed hr hp _) e.y e.op e'.op
      (some ⟨muAt (seen g c.cells) (PK.of s.1.1 t) (formatted ctx M), salt, ds, sum, seen g c.cells (.spin o.kid
        (muAt (seen g c.cells) (PK.of s.1.1 t) (formatted ctx M)) salt ds)⟩) (r.count + 1)
      ((r.p, ⟨r.h, o.S, PK.of s.1.1 t, o.terms⟩, formatted ctx M) :: s.2.log) (fun _ => List.count_le_count_cons ..)
      (fun _ _ => rfl) (.inl (Option.some_ne_none _)) fun _ _ => .rfl
    simp only [ho, ht, update_self, Run.vouch, left_bind, en, PMF.pure_bind, left_map, Plan.right_bind, mine, ne_eq,
      not_false_eq_true, if_true, if_false, Plan.right_pure, Plan.right_map, e4, cm] at k ⊢
    exact follows_shown k fun _ _ k => k.1
  subst mine
  obtain ⟨D, msgs, lv⟩ := (h.note n1 L).live r hr
  obtain ⟨lo, o', ho', made, -⟩ := lv.nonces n e hn
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨hd, eh, made⟩ := made free
  obtain ⟨-, -, -, -, pd, -, -, key⟩ := lv.opened o ho
  have shown (ρ off) : right' g (core P I (.open r.count (formatted ctx M) ρ (s.1.1.2, off))) (s.1.1, st) =
      P.nonce.map fun y => (some (enc P.b (image s.1.1.2 (rotP ρ y))), s.1.1, { st with sessions := (update st.sessions r.count
        (some ⟨muAt (bare g) (PK.of s.1.1 t) (formatted ctx M), chAt (bare g) (muAt (bare g) (PK.of s.1.1 t) (formatted ctx M))
          (steered P.R s.1.1.2 (dec (off + enc P.b (image s.1.1.2 (rotP ρ y))))), y.1, ρ⟩)) }) := by
    rw [right_core, coreStep, fixed_map, lateStep]
    · simp only [ShortLived.step, key t ht, lv.unused _ le_rfl]
      rw [if_pos lt]
      simp only [fixed_bind, fixed_draw', fixed_mu, fixed_challenge, PMF.pure_bind, fixed_pure, PMF.map, PMF.bind_bind,
        comp_def, signer, rounded]
    · exact fun _ _ c => nomatch c
  simp only [ho, ht, update_self, Run.vouch, left_bind, en, left_map, ne_eq, not_true_eq_false, if_false, if_true,
    showNonceBox, showNonce, left_show g ℓ eh made, Plan.right_bind, Plan.right_map, right_othersNonce, shown, right_sample,
    PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.pure_map, PMF.pure_bind, comp_def, left_pure, Plan.right_pure,
    Option.getD_some, enc_image_rotP, rot_neg_rot, update_idem, e4, ← cm]
  have old {k e' x} (c : update r.nonces n (some x) k = some e') (ne : k ≠ n) : r.nonces k = some e' :=
    (update_of_ne ne ..).symm.trans c
  have below {k e'} (c : r.nonces k = some e') (hb : e'.bound ≠ none) : d.slots k < r.count := by
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 hb
    obtain ⟨-, o', -, -, k2⟩ := lv.nonces k e' c
    exact (k2 β hβ).2.1
  have out : r.count ∉ D := fun c => lt_irrefl _ (mem_range.1 (lv.ledger.1 c))
  have G := h.good ℓ r hr
  refine .bind _ fun y _ => .bind _ fun op _ => .pure ⟨rfl, rfl, rfl, (h.note n1 L).put (next := s.2.next)
    (fun _ c => by cases hr.symm.trans c; exact ⟨rfl, le_rfl⟩) ⟨G.1, le_rfl, G.2.1, G.2.2.1, fun o' c => G.2.2.2 o' (ho.trans c)⟩
    (h.below ℓ r hr) ?_ (by rw [← e3]; rfl) (by rw [cells_nonce]; exact congrArg (update · _ _) h.cells)
    (grows_show (handle_eq.1 eh).1 _ _ rfl ⟨rfl, rfl⟩) (fun _ m => .inl m) written_show (fun _ _ _ e => .inl e)
    (fun y dg pd' m => ?_) (fun _ => List.count_le_count_cons ..) exposed_put (fun c => absurd rfl c) fun _ =>
      ⟨D, update msgs r.count (formatted ctx M), fun c => (nomatch c), fun o' c => ?_, fun k e' c => ?_,
      fun k k' e₁ e₂ c₁ b₁ c₂ b₂ eq => ?_, fun k l => ?_, fun k e' c => ?_, ⟨lv.ledger.1.trans (range_mono (Nat.le_succ _)),
      lv.ledger.2.1, fun j => le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (lv.ledger.2.2 j)⟩, fun c => (nomatch c),
      fun v hv => ?_⟩⟩
  · simp only [wipe, wipe_update]
    exact congrArg (fun z : Run I.PK P.b => (⟨z.p, z.L, z.h, z.i, z.s, z.op, z.cm, some o, some t, update z.nonces n _, z.made,
      r.count + 1, z.answered, z.ledger, z.spent⟩ : Run I.PK P.b)) w
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inl m
  · cases c
    obtain ⟨a1, a2, a3, a4, pd', a5, a6, a7⟩ := lv.opened o ho
    exact ⟨a1, a2, a3, a4, pd', .tail _ a5, a6, fun t' c => a7 t' (ht.trans c)⟩
  · by_cases ne : k = n
    · subst ne
      obtain rfl := put_some c
      refine ⟨lo, o, rfl, fun c => (nomatch c), fun β c => ?_⟩
      cases c
      simp only [Desk.put, update_self]
      refine ⟨own, Nat.lt_succ_self _, out, n2, _, .head _, ?_⟩
      rw [chOf, rot_sub, ← sub_add]
      simp only [mu_bare, Run.place]
      rfl
    · obtain ⟨l, o', ho', m1, m2⟩ := lv.nonces k e' (old c ne)
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      simp only [Desk.put, update_of_ne ne]
      refine ⟨l, o, rfl, fun b => (m1 b).skip (fun v => ne (by have := (handle_eq.1 eh).2; omega)) .., fun β hβ => ?_⟩
      obtain ⟨a1, a2, a3, a4, pd', a5, a6⟩ := m2 β hβ
      exact ⟨a1, Nat.lt_succ_of_lt a2, a3, a4, pd', .tail _ a5, by rw [update_of_ne a2.ne]; exact a6⟩
  · dsimp only [Desk.put] at eq
    by_cases n₁ : k = n <;> by_cases n₂ : k' = n
    · rw [n₁, n₂]
    · subst n₁; rw [update_self, update_of_ne n₂] at eq; exact absurd (below (old c₂ n₂) b₂) (by omega)
    · subst n₂; rw [update_self, update_of_ne n₁] at eq; exact absurd (below (old c₁ n₁) b₁) (by omega)
    · rw [update_of_ne n₁, update_of_ne n₂] at eq
      exact lv.slots k k' e₁ e₂ (old c₁ n₁) b₁ (old c₂ n₂) b₂ eq
  · dsimp only at l ⊢
    rw [update_of_ne (by omega)]; exact lv.unused k (by omega)
  · by_cases ne : k = r.count
    · subst ne; rw [← put_some c]; dsimp only; exact light_chAt (bare g) _ _
    · exact lv.light k e' ((update_of_ne ne ..).symm.trans c)
  · dsimp only
    rw [update_of_ne fun c : i = r.count => out (c ▸ hi)]
  · cases hv
    obtain ⟨a1, a2⟩ := lv.log _ vouch
    refine ⟨fun k e' c => ?_, fun m => ?_⟩
    · by_cases ne : k = r.count
      · subst ne; obtain rfl := put_some c; rw [update_self]
      · rw [update_of_ne ne]; exact a1 k e' ((update_of_ne ne ..).symm.trans c)
    · rw [count_put, List.count_cons]
      refine add_le_add (a2 m) ?_
      split_ifs with c c'
      · rfl
      · exact absurd (by rw [c]; exact beq_self_eq_true _) c'
      · exact zero_le_one
      · rfl
end Nilas.Steps
