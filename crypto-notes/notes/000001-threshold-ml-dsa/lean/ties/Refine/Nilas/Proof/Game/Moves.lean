import Refine.Nilas.Proof.Game.Plain
/-! # Open, Finish, Reveal and Answer in the two games -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (keys : List (Bytes × Kept)) (ps : List Party)

theorem below_refuse (ℓ : ℕ) (t : NotesE) (e : Abort) (no : NoteE) (m) : below g a keys (refuseE ℓ t e no) m =
    PMF.pure (some (.Err e), { t with runs := update t.runs ℓ (some no) }, m) := below_pure ..
theorem small_signers {O : Oracles} {L} {x : party.Share} {z : Nilas.Run Bytes Y.P.b} {o} {grp}
    (hg : GroupIs O grp Y.P L Y.set) (h : HoldsShare O Y.set Y.P L x z o) (ho : z.opened = some o) :
    ∀ o' ∈ z.opened, ∀ j ∈ o'.S, j < 256 := by
  intro o' e j hj
  rw [ho] at e; cases e
  have := h.2.2.2.2.1.2.2.1 j hj
  have := hg.1.2.2.1
  omega

theorem follows_open (H : Claim) (ℓ : ℕ) (request : Slice U8) (τ : certificate.Terms) :
    Follows C g a ps (.open ℓ request τ) := fun s t m r => by
  by_cases sh : Short request
  swap
  · have e1 : onCode C g a (.open ℓ request τ) s = PMF.pure (none, s) := congrArg PMF.pure (if_neg sh)
    have e2 : onModel g a (keysOf ps) (.open ℓ request τ) (t, m) = PMF.pure (none, t, m) := by
      show below g a (keysOf ps) (onNoteE ℓ t _ _) m = _
      unfold onNoteE; split
      · rw [if_neg fun c => sh c.2.1, below_pure]
      · rw [below_pure]
    rw [e1, e2]; exact Coupled.pure ⟨rfl, r⟩
  have e1 : onCode C g a (.open ℓ request τ) s = PMF.pure (onRun ℓ s (@«open» (C.X (C.O g a)) request τ)) :=
    congrArg PMF.pure (if_pos sh)
  rw [e1]
  refine on_run' C g a (keysOf ps) r _ _ _ PMF.pure (fun _ => rfl) (fun x y z h c => ?_) fun x y z hx hz hc h c => ?_
  · have := h.2.2.2.2.2.1
    unfold «open»; split
    · next e => rw [e] at this; exact absurd ⟨sh, this.1⟩ c
    · rfl
  obtain ⟨h1, h2, hg, hr, h3, hs, hh⟩ := h
  cases e : x.stage with
  | opened _ => rw [e] at hs; have := hs.1; have := c.2; omega
  | signer _ => rw [e] at hs; have := hs.1; have := c.2; omega
  | gone => rw [e] at hs; have : y.stage = 3 := hs; have := c.2; omega
  | offer w =>
    rw [e] at hs; obtain ⟨-, ho⟩ := hs
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    obtain ⟨res, er, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.1 (C.X (C.O g a)) x.grp w z
      request τ (C.runs g a).1 hg ho (by unfold Short at sh; omega))
    have none : ∀ n, x.held n = none ∧ y.held n = none := fun n => by
      have := hh n
      rcases e' : x.held n with _ | u | u <;> rw [e'] at this
      · exact ⟨rfl, this⟩
      all_goals obtain ⟨-, o, c, -⟩ := this; rw [ho.2.2.2.2.2.2.2.1] at c; cases c
    have tied : ∀ (z' : Nilas.Run Bytes Y.P.b) u j, Always z z' ∧ z'.nonces = z.nonces ∧ z'.spent = z.spent →
        Tied ps { x with stage := u } { y with stage := j } z' := fun z' _ _ k =>
      hr.2.keep k.1 (fun j => by rw [k.2.1]) k.2.2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    have gone : ∀ z' : Nilas.Run Bytes Y.P.b, (z'.p = z.p ∧ z'.L = z.L ∧ z'.made = z.made) ∧ Always z z' ∧
        z'.nonces = z.nonces ∧ z'.spent = z.spent → RunRel (C.O g a) ps { x with stage := .gone } { y with stage := 3 } z' :=
      fun z' k => ⟨h1, k.1.1.trans h2, k.1.2.1 ▸ hg, ⟨hr.1, tied z' _ _ k.2⟩, h3.trans k.1.2.2.symm, rfl,
        fun n => by rw [(none n).1]; exact (none n).2⟩
    have same := gone z ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [«open», e, value_ok er, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    revert post
    rcases termsOf (bytes request.val) with _ | ⟨τ', n⟩
    · rintro rfl; dsimp only; rw [below_refuse]; exact Coupled.pure ⟨rfl, r.left hz same⟩
    dsimp only
    split
    · rintro rfl; rw [below_refuse]; exact Coupled.pure ⟨rfl, r.left hz same⟩
    rcases openOf Y.T ((bytes request.val).drop n) with _ | ⟨S, ds, salt, sum⟩
    · rintro rfl; dsimp only; rw [below_refuse]; exact Coupled.pure ⟨rfl, r.left hz same⟩
    dsimp only
    rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.open Y.P S ds salt sum (terms τ) z) with _ | ⟨v, z'⟩
    · exact False.elim
    have law := fixed_onRun g (keysOf ps) hz hc (on_tables a C g (within_open _ hg.1.2.2.1 (by simp only [terms]; scalar_tac)
      (by simp only [terms]; scalar_tac) (by have := hg.1; have := hg.2.2.2.2.2.2.2.2.2.1; unfold Nilas.Committee.Ok at *; omega)) ev)
    have k := frame_open ev
    rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.open ℓ S ds salt sum (terms τ)) m).via _) = _ from law,
      PMF.pure_bind]
    rcases v with k' | op <;> rcases res with ⟨w', reply⟩ | k'' <;> intro post <;> try exact post.elim
    · dsimp only; rw [below_pure, refusal_abortOf post]; exact Coupled.pure ⟨rfl, r.update ℓ (gone z' k)⟩
    · dsimp only; rw [below_pure, post.2.2]
      exact Coupled.pure ⟨rfl, r.update ℓ ⟨h1, k.1.1.trans h2, k.1.2.1 ▸ hg, ⟨hr.1, tied z' _ _ k.2⟩,
        h3.trans k.1.2.2.symm, ⟨rfl, k.1.2.1 ▸ post.1⟩, fun n => by rw [(none n).1]; exact (none n).2⟩⟩

theorem RunRel.signer {O : Oracles} {ps x y} {z : Nilas.Run Bytes Y.P.b} (h : RunRel O ps x y z) (c : y.stage = 2) :
    ∃ w, x.stage = .signer w := by
  have hs := h.2.2.2.2.2.1
  cases e : x.stage <;> rw [e] at hs
  · have := hs.1; omega
  · have := hs.1; omega
  · exact ⟨_, rfl⟩
  · have : y.stage = 3 := hs; omega
/-- A signer that moved, with nonce `n` in its new state. -/
theorem RunRel.moved {O : Oracles} {ps x y w w' n u v l} {z z' : Nilas.Run Bytes Y.P.b} (h : RunRel O ps x y z)
    (e : x.stage = .signer w) (k : Stays z z' ∧ z'.key = z.key ∧ ∀ j, j ≠ n → z'.nonces j = z.nonces j)
    (hw : HoldsSigner O Y.set Y.P z.L w' z') (hn : HeldRel O z' n u v)
    (ht : Tied ps { x with stage := .signer w', held := update x.held n u } { y with held := update y.held n v, spent := l } z') :
    RunRel O ps { x with stage := .signer w', held := update x.held n u } { y with held := update y.held n v, spent := l } z' := by
  obtain ⟨h1, h2, hg, hr, h3, hs, hh⟩ := h
  rw [e] at hs
  obtain ⟨s1, -, s4⟩ := hs
  refine ⟨h1, k.1.1.trans h2, k.1.2.1 ▸ hg, ⟨hr.1, ht⟩, h3.trans k.1.2.2.1.symm, ⟨s1, k.1.2.1 ▸ hw, ?_⟩,
    held_update hh k.1 k.2.2 hn⟩
  simpa only [Nilas.Run.vouch, k.1.2.2.2.1, k.2.1, k.1.2.2.2.2.2] using s4
theorem zBits_eq (ok : Y.Ok) {w : params.Row} (h : RowFor w Y.T) : w.z_bits.val = Y.zBits := by
  obtain ⟨m, e, -, hm⟩ := h
  obtain rfl : m = Y.row := Option.some.inj (e.symm.trans ok)
  have : ∀ x ∈ furtherTable, furtherTable.lookup x.1 = some x.2 := by decide
  rw [Setting.zBits, this _ hm]; rfl

theorem follows_answer (H : Claim) (ok : Y.Ok) (ℓ n : ℕ) (request : Slice U8) :
    Follows C g a ps (.answer ℓ n request) := fun s t m r => by
  refine on_run' C g a (keysOf ps) r _ _ _ PMF.pure (fun _ => rfl) (fun x y z h c => ?_) fun x y z hx hz hc h c => ?_
  · have h1 := h.2.2.2.2.2.1
    have h2 := h.2.2.2.2.2.2 n
    unfold answer; split
    · next e e' => rw [e] at h1; rw [e'] at h2; exact absurd ⟨h1.1, h2.1⟩ c
    · rfl
  obtain ⟨w, e⟩ := h.signer c.1
  have hs := h.2.2.2.2.2.1
  have hn := h.2.2.2.2.2.2 n
  have hg := h.2.2.1
  rw [e] at hs
  rcases e' : x.held n with _ | b | b <;> rw [e'] at hn
  · cases c.2.symm.trans hn
  · cases c.2.symm.trans hn.1
  obtain ⟨-, o, ho, u, hu, hb⟩ := hn
  obtain ⟨o', k', ho', -, hsh, -⟩ := id hs.2.1
  cases ho.symm.trans ho'
  obtain ⟨⟨res, w'⟩, er, -, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.2.2.1
    (C.X (C.O g a)) x.grp w z b n u o request (C.runs g a).1 hg hs.2.1 ho hu (hsh.2.2.2.2.2.1 ▸ hb))
  simp only [answer, e, e', value_ok er, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  revert post
  rcases openingsOf Y.T (bytes request.val) with _ | ops
  · rintro ⟨rfl, p⟩; dsimp only; rw [below_refuse]
    exact Coupled.pure ⟨rfl, r.left hz (h.moved e ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩ p rfl
      (h.2.2.2.1.2.keep ⟨rfl, rfl, rfl, rfl⟩ (fun _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))⟩
  dsimp only
  rw [C.matrix g a]
  rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.answer Y.P a n ops z) with _ | ⟨v, z'⟩
  · exact False.elim
  have law := fixed_onRun g (keysOf ps) hz hc (on_tables a C g (within_answer _ a (small_signers hg hsh ho) fun u' hu' β hβ => by
    obtain ⟨-, -, -, -, β', e1, e2, -⟩ := hb
    cases hu.symm.trans hu'; cases e1.symm.trans hβ
    rw [← e2, List.length_ofFn]) ev)
  obtain ⟨k, ka, ks⟩ := frame_answer ev
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.answer ℓ n ops) m).via _) = _ from law, PMF.pure_bind]
  rcases v with k' | zz <;> rcases res with reply | k'' <;> intro post <;> try exact post.elim
  · dsimp only; rw [below_pure, refusal_abortOf post.1]
    refine Coupled.pure ⟨rfl, r.update ℓ ?_⟩
    by_cases sp : k' = .opening ∨ k' = .budget
    · obtain ⟨u', q1, q2, q3⟩ := (if_pos (c := Spends (.error k')) sp).mp ks
      rw [if_pos sp]
      exact h.moved e k post.2 rfl (h.2.2.2.1.2.spend ka q1 q2 q3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    · obtain rfl : z' = z := (if_neg (c := Spends (.error k')) sp).mp ks
      rw [if_neg sp]
      exact h.moved e k post.2 rfl (h.2.2.2.1.2.keep ka (fun _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
  · dsimp only; rw [below_pure, post.2, zBits_eq ok h.2.2.2.1.1]
    obtain ⟨u', q1, q2, q3⟩ := (if_pos (c := Spends (.ok zz)) trivial).mp ks
    exact Coupled.pure ⟨rfl, r.update ℓ (h.moved e k post.1 rfl
      (h.2.2.2.1.2.spend ka q1 q2 q3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))⟩

theorem follows_reveal (H : Claim) (ℓ n : ℕ) (request ctx M : Slice U8) :
    Follows C g a ps (.reveal ℓ n request ctx M) := fun s t m r => by
  refine on_run' C g a (keysOf ps) r _ _ _ (fun y => PMF.pure (match y, s.runs ℓ with
    | (some (.Ok v), s'), some r =>
      (some (.Ok v), { s' with log := (r.p, r.vouch, Nilas.formatted (bytes ctx.val) (bytes M.val)) :: s'.log })
    | y, _ => y)) (fun _ => rfl) (fun x y z h c => ?_) fun x y z hx hz hc h c => ?_
  · have h1 := h.2.2.2.2.2.1
    have h2 := h.2.2.2.2.2.2 n
    unfold reveal; split
    · next e e' => rw [e] at h1; rw [e'] at h2; exact absurd ⟨h1.1, h2.1⟩ c
    · rfl
  obtain ⟨w, e⟩ := h.signer c.1
  have hs := h.2.2.2.2.2.1
  have hn := h.2.2.2.2.2.2 n
  have hg := h.2.2.1
  rw [e] at hs
  rcases e' : x.held n with _ | b | b <;> rw [e'] at hn
  · cases c.2.symm.trans hn
  swap
  · cases c.2.symm.trans hn.1
  obtain ⟨-, o, ho, u, hu, hb⟩ := hn
  obtain ⟨o', k', ho', -, hsh, -⟩ := id hs.2.1
  cases ho.symm.trans ho'
  obtain ⟨⟨res, w'⟩, er, -, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.2.1
    (C.X (C.O g a)) x.grp w z b n u o request ctx M (C.runs g a).1 hg hs.2.1 ho hu (hsh.2.2.2.2.2.1 ▸ hb))
  simp only [reveal, e, e', value_ok er, Option.map_some, hx]
  refine ⟨_, rfl, ?_⟩
  have still := fun p => r.left hz (h.moved (n := n) (u := none) (v := none) e
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩ (w' := w') p rfl
    (h.2.2.2.1.2.keep ⟨rfl, rfl, rfl, rfl⟩ (fun _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))
  revert post
  rcases revealOf Y.T Y.row.b (bytes request.val) with _ | ⟨salt, ds, sum, ctx', M'⟩
  · rintro ⟨rfl, p⟩; dsimp only; rw [below_refuse]; exact Coupled.pure ⟨rfl, still p⟩
  dsimp only
  by_cases d : (ctx', M') ≠ (bytes ctx.val, bytes M.val)
  · rw [if_pos d, if_pos d]; rintro ⟨rfl, p⟩; rw [below_refuse]; exact Coupled.pure ⟨rfl, still p⟩
  rw [if_neg d, if_neg d, C.matrix g a]
  cases not_not.1 d
  rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.reveal Y.P a n salt ds sum (bytes ctx.val) (bytes M.val) z)
    with _ | ⟨v, z'⟩
  · exact False.elim
  have law := fixed_onRun g (keysOf ps) hz hc (on_tables a C g (within_reveal _ a) ev)
  obtain ⟨k, ka, kn, ks⟩ := frame_reveal ev
  have tied := fun u v => h.2.2.2.1.2.keep (x' := { x with stage := .signer w', held := update x.held n u })
    (y' := { y with held := update y.held n v }) ka kn ks ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.reveal ℓ n salt ds sum (bytes ctx.val) (bytes M.val))
    m).via _) = Common.fixed g (Prog.via _ (Prog.bind _ _)) from rfl, via_bind, fixed_bind, law, PMF.pure_bind]
  rcases v with k' | op <;> rcases res with ⟨bd, reply⟩ | k'' <;> intro post <;> try exact post.elim
  · refine (PMF.pure_bind _ _).symm ▸ ?_
    dsimp only; rw [below_pure, refusal_abortOf post.1]; exact Coupled.pure ⟨rfl, r.update ℓ (h.moved e k post.2 rfl (tied ..))⟩
  · obtain ⟨p1, p2, u', p3, p4⟩ := post
    have moved := h.moved (u := some (.bound bd)) (v := some true) e k p1
      ⟨rfl, o, k.1.2.2.2.1 ▸ ho, u', p3, by rw [Nilas.Run.place, k.1.2.2.2.2.1]; rwa [hsh.2.2.2.2.2.1] at p4⟩ (tied ..)
    obtain ⟨-, -, v, hv, hvb⟩ := moved.2.2.2.2.2.1
    rw [C.matrix g a] at hv
    have r' := r.update ℓ moved
    refine (PMF.pure_bind _ _).symm ▸ ?_
    simp only [update_self, Option.bind_eq_bind, Option.bind_some, Option.mem_def.1 hv, hz, Option.elim]
    rw [below_pure, p2]
    exact Coupled.pure ⟨rfl, r'.sound, r'.keys, r'.corrupt, r'.noted, r'.next, r'.counted,
      by simp only [List.map_cons, r.log, hvb, h.2.1], r'.runs, r'.parties, r'.coins⟩

theorem vouch_length (v : Nilas.Vouch) : 64 ≤ v.bytes.length := by
  simp only [Nilas.Vouch.bytes, List.append_assoc]
  rw [List.length_append, List.length_ofFn]; exact Nat.le_add_right ..
theorem follows_finish (H : Claim) (good : Good C g a ps) (ℓ : ℕ) (request : Slice U8) :
    Follows C g a ps (.finish ℓ request) := fun s t m r => by
  refine on_run C g a (keysOf ps) r _ _ (fun rnd y => PMF.pure (match y, s.runs ℓ with
      | (some (.Ok σ), s'), some r => (some (.Ok σ), { s' with coins := (r.p, rnd) :: s'.coins })
      | y, _ => y)) (unif Coins) (@finish (C.X (C.O g a)) request) (fun _ _ => rfl)
    (fun _ x y z h c => ?_) fun x y z hx hz hc h c => ?_
  · have h1 := h.2.2.2.2.2.1
    unfold finish; split
    · next e => rw [e] at h1; exact absurd h1.1 c
    · rfl
  obtain ⟨h1, h2, hg, hr, h3, hs, hh⟩ := h
  cases e : x.stage with
  | offer _ => rw [e] at hs; have := hs.1; omega
  | signer _ => rw [e] at hs; have := hs.1; omega
  | gone => rw [e] at hs; have : y.stage = 3 := hs; omega
  | opened w =>
    rw [e] at hs; obtain ⟨-, ho⟩ := hs
    obtain ⟨o, ho', -, hsh, -⟩ := id ho
    obtain ⟨res, er, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.1 (C.X (C.O g a))
      x.grp w z request (C.runs g a).1 hg ho)
    have tied : ∀ (z' : Nilas.Run Bytes Y.P.b) u v j, Always z z' ∧ z'.nonces = z.nonces ∧ z'.spent = z.spent →
        Tied ps { x with stage := u, vouch := v } { y with stage := j } z' := fun z' _ _ _ k =>
      hr.2.keep k.1 (fun j => by rw [k.2.1]) k.2.2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    have gone : ∀ z' : Nilas.Run Bytes Y.P.b, Stays z z' → Always z z' ∧ z'.nonces = z.nonces ∧ z'.spent = z.spent →
        RunRel (C.O g a) ps { x with stage := .gone } { y with stage := 3 } z' := fun z' k kn =>
      ⟨h1, k.1.trans h2, k.2.1 ▸ hg, ⟨hr.1, tied z' _ _ _ kn⟩, h3.trans k.2.2.1.symm, rfl,
        fun n => (hh n).keep k (congrFun kn.2.1 n)⟩
    have refused : ∀ k, res = .Err k → ∀ rnd, @finish (C.X (C.O g a)) request rnd x =
        some (some (.Err k), { x with stage := .gone }) := fun k ek rnd => by
      simp only [finish, e, value_ok er, ek, Option.bind_some]
    revert post
    rcases openingsOf Y.T (bytes request.val) with _ | ops
    · intro ek; refine ⟨_, refused _ ek, ?_⟩
      dsimp only; rw [below_refuse, PMF.bind_const]
      exact Coupled.pure ⟨rfl, r.left hz (gone z ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)⟩
    dsimp only
    rw [C.matrix g a]
    rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.finish Y.P a ops z) with _ | ⟨v, z'⟩
    · exact False.elim
    have law := fixed_onRun g (keysOf ps) hz hc (on_tables a C g (within_finish _ a (small_signers hg hsh ho')) ev)
    obtain ⟨k, kn, ki, kv⟩ := frame_finish ev
    rw [below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.finish ℓ ops) m).via _) =
      Common.fixed g (Prog.via _ (Prog.bind _ _)) from rfl, via_bind, fixed_bind, law, PMF.pure_bind]
    rcases v with k' | mm <;> rcases res with ⟨w', st⟩ | k'' <;> intro post <;> try exact post.elim
    · refine ⟨_, refused _ rfl, ?_⟩
      dsimp only
      rw [PMF.bind_const]
      refine (PMF.pure_bind _ _).symm ▸ ?_
      dsimp only; rw [below_refuse, refusal_abortOf post, if_neg fun c => ki (congrArg _ c)]
      exact Coupled.pure ⟨rfl, r.update ℓ (gone z' k kn)⟩
    · obtain ⟨p1, -, p3, p4⟩ := post
      obtain ⟨o', t', q1, q2, q3⟩ := kv mm rfl
      have sb : bytes st.bytes.val = Nilas.Vouch.bytes ⟨z'.h, o'.S, PK.of a t', o'.terms⟩ :=
        List.append_cancel_left (List.cons.inj (List.cons.inj (p4.trans q3)).2).2
      have moved : RunRel (C.O g a) ps { x with stage := .signer w', vouch := bytes st.bytes.val } { y with stage := 2 } z' :=
        ⟨h1, k.1.trans h2, k.2.1 ▸ hg, ⟨hr.1, tied z' _ _ _ kn⟩, h3.trans k.2.2.1.symm, ⟨rfl, k.2.1 ▸ p1,
          ⟨z'.h, o'.S, PK.of a t', o'.terms⟩, by simp only [Nilas.Run.vouch, q1, q2, C.matrix g a, Option.mem_def], sb.symm⟩,
          fun n => (hh n).keep k (congrFun kn.2.1 n)⟩
      obtain ⟨⟨u, hu, hid⟩, hkey, -⟩ := hr.2
      have hs : x.id.set = Y.ids := (good _ (List.mem_of_getElem? hu) _ hid).1
      obtain ⟨-, b2, b3, b4, b5⟩ := hsh.1
      have signed := fun rnd : Coins => spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.1
        (C.X (C.O g a)) x.grp st x.id (arr 32#usize rnd) (C.runs g a).1 hg (by omega) (by omega) (by
          rw [← bytes_length, sb]; exact vouch_length _))
      have head : fix 64 (bytes st.bytes.val) = ans (C.O g a) Y.set Y.P.b (.list z.L) := by
        rw [sb, ← b2, ← k.2.2.2.2.2]
        simp only [Nilas.Vouch.bytes, List.append_assoc]
        exact fix_head ..
      simp only [head, ne_eq, not_true, if_false, p3, hkey, if_true, hs, p4,
        show ∀ rnd : Coins, Rust.fixed 32 (arr 32#usize rnd).val = rnd from fun _ => fixed_arr 32#usize _] at signed
      refine ⟨fun rnd => (some (((C.O g a).sign Y.set (bytes x.id.secret.val) mm rnd).elim (.Err .Identity) .Ok),
        { x with stage := .signer w', vouch := bytes st.bytes.val }), fun rnd => ?_, ?_⟩
      · obtain ⟨v, ev', pv⟩ := signed rnd
        simp only [finish, e, value_ok er, Option.bind_some, value_ok ev', Option.map_some]
        revert pv
        cases (C.O g a).sign Y.set (bytes x.id.secret.val) mm rnd <;> cases v <;> intro pv <;> try exact pv.elim
        · rw [pv]; rfl
        · rw [← pv]; rfl
      dsimp only
      rw [hz]
      simp only [Option.elim, h2]
      rw [show ∀ (p : Nilas.Full Y.P Y.I _) k, (p >>= k : Nilas.Full Y.P Y.I (Except Nilas.Abort Bytes × Nilas.State Y.P Y.I)) =
          p.bind k from fun _ _ => rfl, via_bind, fixed_bind, fixed_signBy C g a ps good hu, PMF.bind_map, PMF.bind_bind]
      refine coupled_each _ fun rnd => ?_
      refine (PMF.pure_bind _ _).symm ▸ ?_
      simp only [hid, Option.bind_some, hx]
      cases (C.O g a).sign Y.set (bytes x.id.secret.val) mm rnd
      · refine (below_pure g a (keysOf ps) _ _).symm ▸ Coupled.pure ⟨rfl, ?_⟩
        simpa only [if_true] using r.update ℓ moved
      · simp only [Option.map_some, signed_eq]
        have r' := r.update ℓ moved
        exact (below_pure g a (keysOf ps) _ _).symm ▸ Coupled.pure ⟨rfl, r'.sound, r'.keys, r'.corrupt, r'.noted, r'.next,
          r'.counted, r'.log, r'.runs, r'.parties, congrArg₂ List.cons (by rw [h1]) r'.coins⟩
end Refine.Nilas.Code
