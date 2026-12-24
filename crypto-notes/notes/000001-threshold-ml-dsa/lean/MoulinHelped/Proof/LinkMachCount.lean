import MoulinHelped.Proof.LinkMachActs
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
variable {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} {G : Setup} (k : Kit G)

theorem Only.mono {ok ok' : Q → Prop} {p : Prog Q R α} (h : Only ok p) (u : ∀ x, ok x → ok' x) : Only ok' p := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨u x h.1, fun y => ih y (h.2 y)⟩
theorem only_serve {ok : Q → Prop} {ok' : Z → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} (u : ∀ x s, ok x → Only ok' (h x s))
    {p : Prog Q R α} (v : Only ok p) (s : σ) : Only ok' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b (v b) s
  | ask x f ih => exact only_bind (u x s v.1) fun r => ih r.1 (v.2 r.1) r.2
theorem only_via {ok : Q → Prop} {ok' : Z → Prop} {r : (x : Q) → Prog Z V (R x)} (u : ∀ x, ok x → Only ok' (r x))
    {p : Prog Q R α} (v : Only ok p) : Only ok' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b (v b)
  | ask x f ih => exact only_bind (p := r x) (u x v.1) fun y => ih y (v.2 y)
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact ih
  | ask x f ih => exact ⟨trivial, ih⟩
theorem only_each {ok : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem calls_only {c : Q → Bool} {p : Prog Q R α} (h : Only (c · = false) p) (n : ℕ) : Law.Calls c p n := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨by rw [h.1]; exact Nat.zero_le _, fun y => by rw [h.1]; exact ih y (h.2 y)⟩
theorem calls_lower {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem weigh_lower {p : Prog Z V α} {n j : ℕ} (h : Law.Plain (fun _ => true) p n) : Weigh (fun _ => false) j (lower p) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact h
  | ask x f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem lower_map (f : α → β) (p : Prog Z V α) : lower (f <$> p) = f <$> lower p := by
  rw [← lower_raise (f <$> lower p), raise_map, raise_lower]

def isHash : Cell → Bool | .pub (.hash _) => true | _ => false
def watch : Ora ⊕ Cell → Bool := Sum.elim (fun _ => false) isHash
abbrev NoHash (p : Sh β) : Prop := Only (isHash · = false) p
theorem no_own (s : HiddenStore G) (x) : NoHash (s.own x) := by unfold HiddenStore.own; split <;> exact ⟨rfl, fun _ => trivial⟩
theorem no_g (s : HiddenStore G) (w y) : NoHash (s.ask (.g w y)) := by
  rw [HiddenStore.ask]; split
  exacts [no_own .., ⟨rfl, fun _ => trivial⟩]
theorem no_prf (n e w y) : NoHash (HiddenStore.prfAt n e w y) := by cases e <;> exact ⟨rfl, fun _ => trivial⟩
theorem no_gAt (s : HiddenStore G) (e w y) : NoHash (s.gAt e w y) := by cases e; exacts [no_own .., no_g ..]
theorem no_draws (s : HiddenStore G) (x h) : NoHash (s.draws x h) := by
  unfold HiddenStore.draws; split
  exacts [trivial, only_ite (only_map _ (no_own ..)) fun _ => trivial]
def Sec.Hashes : SecretCall G → Prop | .ask _ | .hash _ => True | _ => False
theorem no_plain (s : HiddenStore G) (x : SecretCall G) (h : ¬ Sec.Hashes x) : NoHash (plain k s x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (c | key) | ⟨c, ct, n, x, y⟩ | ⟨c, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, c⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, c⟩⟩
  case ask | hash => exact (h trivial).elim
  case hedge | source | seed => trivial
  case nonce | enc.inr | wideMask => exact fun _ => trivial
  case enc.inl => exact only_ite (fun _ => trivial) trivial
  case outside | tag | refused.inr => exact only_map _ (no_prf ..)
  case check => exact only_ite trivial (only_map _ (no_prf ..))
  case commitHash => exact only_map _ (no_gAt ..)
  case dither => exact only_ite (fun _ => trivial) (only_map _ (only_each fun _ => no_gAt ..))
  all_goals simp only [plain, HiddenStore.answer]
  · refine only_map _ ?_
    split
    exacts [only_bind (no_prf ..) fun _ => only_bind (no_prf ..) fun _ => trivial, trivial]
  · refine only_map _ ?_
    split
    exacts [only_map _ (no_prf ..), trivial]
  · rcases s.pairs.getD n (.inr []) with a | a
    exacts [no_draws .., only_map _ (no_prf ..)]
  · rcases x.input with _ | y
    · trivial
    · rcases s.names.getD n (.inr []) with a | a
      exacts [no_draws .., only_map _ (no_gAt ..)]
  · split
    · trivial
    · refine only_map _ ?_
      rename_i c _; rcases s.disclosed.lookup c with _ | x
      exacts [fun _ => trivial, trivial]
  · rcases x.input with _ | y
    · trivial
    · refine only_map _ ?_
      rcases s.names.getD n (.inr []) with a | a
      exacts [no_prf 2 (.inl a) y.1 y.2, no_gAt s (.inr a) y.1 y.2]
def Calm' : StepCall G ⊕ SecretCall G → Prop | .inl _ => True | .inr x => ¬ Sec.Hashes x
theorem only_ora (p : X β) : Only (watch · = false) (onOra p) := by
  unfold onOra; refine only_via (fun _ _ => ?_) (only_true p); exact ⟨rfl, fun _ => trivial⟩
theorem only_cell {p : Sh β} (h : NoHash p) : Only (watch · = false) (onCell p) := by
  unfold onCell; refine only_via (fun _ u => ?_) h; exact ⟨u, fun _ => trivial⟩
theorem only_low (y : StepCall G ⊕ SecretCall G) (σ) (h : Calm' y) : Only (watch · = false) (low k y σ) := by
  rcases y with x | x
  · exact only_map _ (only_ora _)
  · exact only_map _ (only_cell (only_map _ (no_plain k _ x h)))
theorem calm_inner {p : Low G β} (h : Only Inner p) : Only Calm' p := h.mono fun
  | .inl _, _ => trivial
  | .inr x, u => by cases x <;> first | exact id | cases u
theorem calm_bare (x : StepCall G) : Only Calm' (bare x) := ⟨trivial, fun _ => trivial⟩
theorem calls_host (x : Vault G) (σ : Mach G) : Law.Calls watch (hostM k x σ) 1 ∨ Vault.isOra x := by
  have calm (h : Only Calm' (x.answer false)) : Law.Calls watch (hostM k x σ) 1 ∨ Vault.isOra x :=
    .inl (calls_only (only_map _ (only_serve (only_low k) h _)) 1)
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  · exact .inr rfl
  · exact calm (only_map _ (calm_bare _))
  · exact calm (only_map _ (calm_bare _))
  · exact calm (calm_bare _)
  · exact calm (calm_bare _)
  · refine calm ?_
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (calm_inner (only_mapM fun j => only_seq (only_map _ (only_arc ..)) (only_arc ..))) fun _ => ?_
      have last (c : Prop) [Decidable c] (f : MoulinMajority.Vals → Low G (Response G)) (u : ∀ v, Only Calm' (f v)) :
          Only Calm' (if c then safely .wideMask >>= f else pure 0 >>= f) :=
        only_ite (only_bind (calm_inner (only_safely rfl)) u) (only_bind (only_pure _) u)
      exact only_ite (only_bind (calm_inner (only_mapM fun _ => only_safely rfl)) fun _ => last _ _ fun _ => calm_bare _)
        (only_bind (only_pure _) fun _ => last _ _ fun _ => calm_bare _)
    · exact only_ite (only_bind (calm_inner (only_pads ..)) fun _ => calm_bare _) (calm_bare _)
  · refine calm ?_
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (calm_bare _) fun y => ?_
      split
      exacts [calm_inner (only_seq (only_map _ (only_seeds ..)) (only_keys ..)), trivial]
    · trivial
  · exact calm (calm_inner (only_seeds ..))
  · by_cases h : Sec.Hashes x
    · cases x <;> first | exact h.elim | exact .inr rfl | exact .inl ⟨le_rfl, fun _ => trivial⟩
    · exact calm ⟨h, fun _ => trivial⟩
  · exact calm (only_bind (calm_inner (only_pads ..)) fun _ => calm_bare _)
  · exact calm (calm_bare _)
  · exact calm (calm_inner (only_repad ..))
theorem host_ora (x : Vault G) (σ : Mach G) (h : Vault.isOra x) :
    ∃ f, hostM k x σ = (·, σ) <$> f ∧ Law.Plain (fun _ => true) f 1 := by
  have same (x : Vault G) (y) (u : σ.2.Places σ.1.1 σ.1.2.1 x y) (v : σ.2.Steps σ.1.1 x) :
      ({ σ.2 with misplaced := σ.2.misplaced || decide (¬ σ.2.Places σ.1.1 σ.1.2.1 x y),
                  misstep := σ.2.misstep || decide (¬ σ.2.Steps σ.1.1 x) } : Watch G) = σ.2 := by simp [u, v]
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | ⟨f | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, free⟩ | _ <;> try cases h
  · exact ⟨.ask (.inl z) .ret, congrArg (Prog.ask (Sum.inl z)) (funext fun y => congrArg (fun μ => Prog.ret (y, σ.1, μ))
      (same (.ora z) y trivial trivial)), rfl, Nat.one_pos, fun _ => trivial⟩
  · refine ⟨onCell (σ.1.2.1.ask f), ?_, ?_⟩
    · have e : (Vault.answer false (.sec (.ask f) free)).serve (low k) σ.1 = (·, σ.1) <$> onCell (σ.1.2.1.ask f) := by
        refine (serve_one ..).trans ?_
        simp only [low, noted, plain, HiddenStore.answer, onCell, Hop.via_map, Functor.map_map]; rfl
      rw [hostM, e, Functor.map_map]
      exact congrArg (· <$> _) (funext fun y => congrArg (fun μ => (y, σ.1, μ)) (same (.sec (.ask f) free) y trivial trivial))
    · have one (x) : Law.Plain (fun _ => true) (onCell (σ.1.2.1.own x)) 1 := by
        unfold HiddenStore.own; split <;> exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
      rcases f with y | ⟨w, y⟩ | _
      · exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
      · rw [HiddenStore.ask]; split
        exacts [one _, ⟨rfl, Nat.one_pos, fun _ => trivial⟩]
      · exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
end MoulinHelped.Linking.Mch
