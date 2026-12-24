import Model.AR.BxC
set_option linter.unusedSimpArgs false
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1}
attribute [local irreducible] unifT

theorem keep_refl (x : SB K) : Keep x x := ⟨rfl, rfl, rfl, rfl⟩
theorem newO_eq {x y : SB K} (h : y.1.priv = x.1.priv) (n : KN K) (c : KCall K) : NewO x y n c := ⟨.of_eq h _, fun _ _ => h⟩
theorem newO_val {s s' : ISt K} {k : KS K} {v : Bytes} {c : KCall K}
    (N : NewP (s, k) (s', k) fun u => u = gkey s (.val v) c ∧ (Sound (s, k) → Owned s u)) (r : noOwn c = true → Ro (s, k) s') :
    NewO (s, k) (s', k) (.val v) c := ⟨N.mono fun _ q => ⟨q.1, fun _ => q.2⟩, fun _ q => (r q).priv⟩
theorem val_or (n : KN K) : (∃ v, n = .val v) ∨ isVal n = false := by cases n <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
theorem derive_sec (cd : Codec) (s : ISt K) {h : Nat} (hv : isVal (s.name h) = false) (c : KCall K) :
    ∃ n, boxI cd true s (.derive h c) = s.give n ∧ (n = .der (s.name h) c ∨ ∃ i j th w, ∃ z : Big, c = .vtag i j th w ∧ n = .val (z.take 64)) := by
  simp only [boxI]
  generalize s.name h = n at hv
  cases n <;> first | (cases hv; done) | (cases c <;> first
    | exact ⟨_, rfl, .inl rfl⟩
    | (dsimp only; split <;> first | exact ⟨_, rfl, .inl rfl⟩ | exact ⟨_, rfl, .inr ⟨_, _, _, _, _, rfl, rfl⟩⟩))
theorem derive_tag (cd : Codec) (s : ISt K) {h : Nat} (hv : isVal (s.name h) = false) (i j th w) :
    boxI cd true s (.derive h (.vtag i j th w)) = s.give (match look s.priv (s.name h, .vtag i j th w) with
      | some u => .val (u.take 64) | none => .der (s.name h) (.vtag i j th w)) := by
  simp only [boxI]
  generalize s.name h = n at hv
  cases n <;> first | (cases hv; done) | (dsimp only; split <;> simp only [*])
theorem eval_sec (cd : Codec) (s : ISt K) {h : Nat} (hv : isVal (s.name h) = false) {c : KCall K} (h1 : ∀ i j th w, c ≠ .vtag i j th w)
    (h2 : ∀ e u, c ≠ .nonce e u) : boxI cd true s (.eval h c) = s.under (s.name h) c fun s x => .ret (.big x, s) := by
  simp only [boxI]
  generalize s.name h = n at hv
  cases n <;> first | (cases hv; done) | (cases c <;> first | rfl | exact absurd rfl (h1 _ _ _ _) | exact absurd rfl (h2 _ _))
theorem eval_nonce (cd : Codec) (s : ISt K) {h : Nat} (hv : isVal (s.name h) = false) (e u) : boxI cd true s (.eval h (.nonce e u)) =
    match look s.priv (s.name h, .nonce e u) with
    | some x => .ret (.big x, s)
    | none => .coin (unifT Big) fun x => if x.y ∈ s.seen then Prog.fail else
        .ret (.big x, { s with priv := ((s.name h, .nonce e u), x) :: s.priv, seen := x.y :: s.seen }) := by
  simp only [boxI]
  generalize s.name h = n at hv
  cases n <;> first | (cases hv; done) | rfl
theorem check_sec (cd : Codec) (s : ISt K) {h : Nat} (hv : isVal (s.name h) = false) (c : KCall K) (n : Nat) (tag : Bytes) :
    boxI cd true s (.check h c n tag) =
      .ret (.bit (match look s.priv (s.name h, c) with | some x => decide (tag = x.take n) | none => false), s) := by
  simp only [boxI]
  generalize s.name h = m at hv
  cases m <;> first | (cases hv; done) | rfl
theorem all_boxI (cd : Codec) (nk cm : Nat) (s : ISt K) (k : KS K) (q : BQ K) (hq : Easy q) (hm : ∀ h c, q = .eval h c → ¬ s.Unmade h c) :
    AllK (kstep K nk cm) (fun r k' => Out (s, k) q r.1 (r.2, k')) (boxI cd true s q) k := by
  cases q with
  | hash b =>
    intro r hr
    refine ⟨ev_tau (s, k) fun a v h => ?_, r.1, rfl, hr, rfl⟩
    rcases bx_lazy hr with ⟨_, e⟩ | ⟨e1, e⟩ <;> rw [e]
    · exact h
    · exact bx_keep e1 h
  | ro c =>
    simp only [boxI]
    cases c with
    | pub c => exact all_call s k _ rfl fun s' z r e _ => AllK.ret ⟨r.ev, r.keep.1, r.keep.2, z, rfl, e, r.priv⟩
    | key v c => exact all_callK s k v c fun s' z r e N o => AllK.ret ⟨r.ev, r.keep.1, r.keep.2, z, rfl, e, newO_val N o⟩
  | ek p =>
    intro r hr
    obtain ⟨r', hr', er⟩ := supp_map hr
    obtain ⟨s', u, h1, h2, h3, h4⟩ := supp_withKey hr'
    rw [er, supp_pure h4]; exact ⟨ev_keys h2 h3, rfl, u, h1, rfl⟩
  | mention v => exact ⟨ev_see (s, k) v, keep_refl _, rfl, List.mem_cons_self, rfl⟩
  | hedge p => exact ⟨ev_push' (s, k) rfl, ⟨keep_refl _, rfl⟩, rfl, rfl⟩
  | derive h c =>
    rcases val_or (s.name h) with ⟨v, e⟩ | hv
    · simp only [boxI, e]
      refine all_callK s k v c fun s' z r e' N o => AllK.ret ⟨(r.gives rfl).1, _, (r.gives rfl).2, by rw [r.keep.2], .inl rfl, ?_,
        fun q => ⟨(o q).priv, fun nv => ?_⟩⟩
      · show NewO _ _ (s.name h) c; rw [e]; exact (newO_val N o : NewO (s, k) (s', k) (.val v) c)
      · show DerN _ (s.name h) c _; rw [e, ans_no _ _ q] at *
        exact ⟨z, e', by rw [show c.len = 64 by cases c <;> first | rfl | exact absurd rfl (nv _ _ _ _)]⟩
    · obtain ⟨n, e, hn⟩ := derive_sec cd s hv c
      have ht : ∀ m i j th w, n = .der m (.vtag i j th w) → look s.priv (m, .vtag i j th w) = none := fun m i j th w q => by
        rcases hn with r | ⟨_, _, _, _, _, _, r⟩ <;> rw [q] at r <;> cases r
        rw [derive_tag cd s hv, q] at e
        have := congrArg (fun r : BA K × ISt K => r.2.names) (Prog.ret.inj e)
        revert this; cases look s.priv (s.name h, .vtag i j th w) <;> simp [ISt.push]
      rw [e]
      refine AllK.ret ⟨ev_push (s, k) n ?_ ?_ ht, n, ⟨keep_refl _, rfl⟩, rfl, ?_, newO_eq (x := (s, k)) (y := (s.push n, k)) rfl _ _, fun _ => ⟨rfl, fun nv => ?_⟩⟩
      · rcases hn with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl
      · rcases hn with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl
      · rcases hn with rfl | ⟨_, _, _, _, _, _, rfl⟩; exact .inr rfl; exact .inl rfl
      · rcases hn with rfl | ⟨_, _, _, _, _, q, _⟩
        · show DerN _ (s.name h) c (.der (s.name h) c)
          revert hv; cases s.name h <;> intro hv <;> first | rfl | cases hv
        · exact absurd q (nv _ _ _ _)
  | eval h c =>
    have h1 : ∀ i j th w, c ≠ .vtag i j th w := fun _ _ _ _ e => by subst e; exact hq
    rcases val_or (s.name h) with ⟨v, e⟩ | hv
    · simp only [boxI, e]
      refine all_callK s k v c fun s' z r e' N o => AllK.ret ⟨r.ev, r.keep.1, r.keep.2, z, rfl, ?_⟩
      show ans _ (s.name h) c = _ ∧ NewO _ _ (s.name h) c; rw [e]; exact ⟨e', newO_val N o⟩
    · have nO : ∀ s' : ISt K, NewP (s, k) (s', k) (· = (s.name h, c)) → NewO (s, k) (s', k) (s.name h) c := fun s' N =>
        ⟨N.mono fun _ q => ⟨by rw [q, gkey_sec _ hv], fun a => by rw [hv] at a; cases a⟩, fun a => by rw [hv] at a; cases a⟩
      by_cases h2 : ∃ e u, c = .nonce e u
      · obtain ⟨a, u, rfl⟩ := h2
        rw [eval_nonce cd s hv]
        split
        · rename_i z e'
          exact AllK.ret ⟨.refl _, keep_refl _, rfl, z, rfl, (ans_sec _ hv _).trans e', newO_eq rfl _ _⟩
        · rename_i e'
          intro z _; dsimp only; split
          · exact AllK.fail _ _
          · rename_i hz
            exact AllK.ret ⟨Ev0.up ⟨grow_priv (x := (s, k)) z e' [z.y] (fun _ _ _ => hz) _ (no_early rfl _), fun so => sound_priv z e' [z.y] so
              (fun _ _ _ => ⟨hz, List.mem_cons_self⟩) rfl (due_priv z [z.y] so h1) h1⟩, keep_refl _, rfl, z, rfl,
              (ans_sec _ hv _).trans bx_self, nO _ fun _ _ q => (bx_new q).imp_right (·.1)⟩
      · have h2 : ∀ e u, c ≠ .nonce e u := fun e u q => h2 ⟨e, u, q⟩
        rw [eval_sec cd s hv h1 h2]
        exact all_under s k _ c h1 h2 (fun q => (made_side (hm h c rfl)).resolve_right fun a => by
          rw [hv, valAt_sec _ hv, q] at a; rcases a with a | a <;> cases a) fun s' z r e' N => AllK.ret ⟨r.ev, r.keep.1, r.keep.2, z, rfl, (ans_sec _ hv _).trans e', nO _ N⟩
  | check h c n tag =>
    rcases val_or (s.name h) with ⟨v, e⟩ | hv
    · simp only [boxI, e]
      refine all_callK s k v c fun s' z r e' N o => AllK.ret ⟨r.ev, r.keep.1, r.keep.2, ?_⟩
      show NewO _ _ (s.name h) c ∧ (isVal (s.name h) = false → _) ∧ ∃ t, _ ∧ (_ → ∃ z : Big, _ ∧ ans _ (s.name h) c = _)
      rw [e]; exact ⟨newO_val N o, fun q => (by cases q), _, rfl, fun t => ⟨z, of_decide_eq_true t, e'⟩⟩
    · rw [check_sec cd s hv]
      refine AllK.ret ⟨.refl _, keep_refl _, rfl, newO_eq rfl _ _, fun _ => rfl, _, rfl, fun t => ?_⟩
      show ∃ z : Big, _ ∧ ans s (s.name h) c = _
      rw [ans_sec _ hv]; revert t; cases look s.priv (s.name h, c) <;> intro t
      · cases t
      · exact ⟨_, of_decide_eq_true t, rfl⟩
  | sum sk b =>
    refine AllK.ret ⟨.refl _, rfl, _, rfl, ?_⟩
    show _ ↔ s.bytes (s.name sk) = some b
    cases s.bytes (s.name sk) <;> simp [eq_comm]
  | _ => exact hq.elim
theorem all_boxE (cd : Codec) (nk cm : Nat) (s : ISt K) (k : KS K) (q : BQ K) (hq : Easy q) :
    AllK (kstep K nk cm) (fun r k' => Out (s, k) q r.1 (r.2, k')) (RO.early (boxI cd true) s q) k := by
  cases q with
  | eval h c =>
    by_cases m : s.Unmade h c
    case neg => rw [early_eval m]; exact all_boxI cd nk cm s k _ hq fun _ _ e => by cases e; exact m
    have hv := unmade_sec m
    rw [RO.early, if_pos m]
    intro r hr
    refine AllK.ret ⟨ev_priv (x := (s, k)) r.1 m.2.2 (fun _ _ _ _ e => by have := m.1; dsimp only at e; rw [e] at this; cases this)
      (fun _ _ e => by have := m.1; dsimp only at e; rw [e] at this; cases this) _ fun a u _ q => ⟨fun e => ?_, fun e => ?_⟩,
      keep_refl _, rfl, r.1, rfl, (ans_sec _ hv _).trans bx_self, fun a u q => (bx_new q).imp_right fun e =>
        ⟨by rw [e.1, gkey_sec _ hv], fun a => by rw [hv] at a; cases a⟩, fun a => by rw [hv] at a; cases a⟩
    · rw [e] at q
      rcases bx_lazy hr with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [show look s.early _ = _ from q] at b <;> cases b
      rfl
    · exact ((bx_drop _ fun _ => decide_eq_true_iff).2 a e).trans q
  | check h c n tag =>
    by_cases m : s.Unmade h c ∧ n = 32
    case neg => rw [early_check m]; exact all_boxI cd nk cm s k _ hq fun _ _ => nofun
    rw [RO.early, if_pos m]
    intro r hr
    dsimp only; split
    · exact AllK.fail _ _
    refine AllK.ret ⟨ev_early (s, k) fun a v q => ?_, keep_refl _, rfl,
      newO_eq (x := (s, k)) (y := ({ s with early := r.2 }, k)) rfl _ _, fun _ => rfl, _, rfl, nofun⟩
    rcases bx_lazy hr with ⟨_, e⟩ | ⟨e1, e⟩ <;> rw [e]
    · exact q
    · exact bx_keep e1 q
  | _ => exact all_boxI cd nk cm s k _ hq fun _ _ => nofun
theorem kst_out {c : Cx} {x : SB K} {q : BQ K} {r : BA K × SB K} (hq : Easy q) (h : (c.st K x q).Supp r) : Out x q r.1 r.2 := by
  exact (all_boxE c.cd c.nk c.cm x.1 x.2 q hq).supp (ks_supp hq.pass h)
end E2E.AR
