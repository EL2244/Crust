-- Counterpart under static corruption: `MoulinHelped.Proof.LinkMachCount`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachBase
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Mch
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
  · exact no_own ..
  · split
    exacts [no_own .., ⟨rfl, fun _ => trivial⟩]
theorem no_ask (s : HiddenStore G) (key w y) : NoHash (s.ask (.prf key w y)) := by
  rw [HiddenStore.ask]; split
  exacts [no_own .., ⟨rfl, fun _ => trivial⟩]
theorem no_prf (s : HiddenStore G) (n e w y) : NoHash (s.prfAt n e w y) := by cases e; exacts [⟨rfl, fun _ => trivial⟩, no_ask ..]
theorem no_kem (s : HiddenStore G) (e y) : NoHash (s.kemAt e y) := by
  cases e
  exacts [only_ite (no_ask ..) ⟨rfl, fun _ => trivial⟩, no_ask ..]
theorem no_gAt (s : HiddenStore G) (e w y) : NoHash (s.gAt e w y) := by cases e; exacts [no_own .., no_g ..]
theorem no_draws (s : HiddenStore G) (x h) : NoHash (s.draws x h) := by
  unfold HiddenStore.draws; split
  exacts [trivial, only_ite (only_map _ (no_own ..)) fun _ => trivial]
theorem only_foldlM {ok : Q → Prop} {f : σ → α → Prog Q R σ} (h : ∀ s a, Only ok (f s a)) (l : List α) (s : σ) : Only ok (l.foldlM f s) := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact only_bind (h s a) ih
theorem only_fresh {ok : Q → Prop} (n : ℕ) : Only ok (fresh n : Prog Q R Bytes) := fun _ => trivial
theorem only_fall {ok : Q → Prop} (s : HiddenStore G) (h set pads) : Only ok (s.fall h set pads : Prog Q R _) := by
  unfold HiddenStore.fall
  refine only_bind (only_foldlM (fun _ _ => ?_) _ _) fun _ => only_bind (only_foldlM (fun _ _ => ?_) _ _) fun _ =>
    only_bind (only_foldlM (fun _ _ => only_map _ (only_fresh _)) _ _) fun _ => trivial
  · exact only_ite trivial (only_map _ (only_fresh _))
  · exact only_ite trivial (only_map _ (only_fresh _))
def Sec.Hashes : SecretCall G → Prop | .ask _ | .hash _ => True | _ => False
theorem no_plain (s : HiddenStore G) (x : SecretCall G) (h : ¬ Sec.Hashes x) : NoHash (plain k s x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (c | key) | ⟨c, ct, n, x, y⟩ | ⟨c, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, c⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, c⟩⟩ | ⟨c, set, pads⟩
  case ask | hash => exact (h trivial).elim
  case hedge | source | seed => trivial
  case nonce | enc.inr => exact fun _ => trivial
  case outside => exact only_map _ (no_kem ..)
  case tag | refused.inr => exact only_map _ (no_prf ..)
  case check => exact only_ite trivial (only_map _ (no_prf ..))
  case commitHash => exact only_map _ (no_gAt ..)
  case dither | wide => exact only_ite (fun _ => trivial) (only_map _ (only_each fun _ => no_gAt ..))
  case fall => exact only_fall ..
  all_goals simp only [plain, HiddenStore.answer]
  · rcases s.owner with _ | g
    exacts [trivial, fun _ => trivial]
  · refine only_map _ ?_
    split
    exacts [only_bind (no_kem ..) fun _ => only_bind (no_kem ..) fun _ => trivial, only_ite trivial (only_map _ (no_kem ..))]
  · refine only_map _ ?_
    split
    exacts [only_map _ (no_prf ..), only_ite (only_map _ (no_own ..)) trivial]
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
      exacts [no_prf s 2 (.inl a) y.1 y.2, no_gAt s (.inr a) y.1 y.2]
def Calm' : StepCall G ⊕ SecretCall G → Prop | .inl _ => True | .inr x => ¬ Sec.Hashes x
theorem only_ora (p : X β) : Only (watch · = false) (onOra p) := by
  unfold onOra; refine only_via (fun _ _ => ?_) (only_true p); exact ⟨rfl, fun _ => trivial⟩
theorem only_cell {p : Sh β} (h : NoHash p) : Only (watch · = false) (onCell p) := by
  unfold onCell; refine only_via (fun _ u => ?_) h; exact ⟨u, fun _ => trivial⟩
theorem only_low (y : StepCall G ⊕ SecretCall G) (σ) (h : Calm' y) : Only (watch · = false) (low k y σ) := by
  rcases y with x | x
  · exact only_map _ (only_ora _)
  · exact only_map _ (only_cell (only_map _ (no_plain k _ x h)))
theorem calm_bare (x : StepCall G) : Only Calm' (bare x) := ⟨trivial, fun _ => trivial⟩
theorem calm_safely {x : SecretCall G} (h : x.kept) : Only Calm' (safely x) :=
  ⟨by cases x <;> first | exact id | (cases h), fun _ => trivial⟩
theorem calm_arc (l : Link G) (o i j) : Only Calm' (l.streamsFor o i j) := by
  have one (u : Use) (h : Bool) : Only Calm' (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
      else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0 : Low G Drawn) :=
    only_ite (calm_safely rfl) (only_ite (calm_safely rfl) trivial)
  exact only_bind (only_mapM fun u => only_seq (only_map _ (one u _)) (one u _)) fun _ => trivial
theorem calm_seeds (b) (l : Link G) (c d) : Only Calm' (l.discloseSeeds b c d) := only_map _ (only_mapM fun _ => calm_safely rfl)
theorem calm_keys (b) (l : Link G) (keys) : Only Calm' (l.discloseKeys b keys) := only_map _ (only_mapM fun _ => calm_safely rfl)
theorem calm_wide (x e : ℕ) (r : Broadcast G) (p d) : Only Calm' (wideStep false x e r p d) :=
  only_bind (calm_safely (x := .wide x) rfl) fun _ => calm_bare _
theorem calm_pads (b) (l : Link G) : Only Calm' (l.pads b) :=
  only_map _ (only_mapM fun _ => only_seq (only_map _ (calm_safely rfl)) (calm_safely rfl))
theorem calm_round (l : Link G) (c y) : Only Calm' (l.round false c y) :=
  only_ite (calm_pads ..) (only_bind (calm_bare _) fun _ => only_ite (calm_pads ..) trivial)
theorem calm_signed (l : Link G) (y j) : Only Calm' (l.signed y j) := only_seq (only_map _ (calm_safely rfl)) (calm_safely rfl)
theorem calm_repad (b) (l : Link G) : Only Calm' (l.repad b) :=
  only_map _ (only_mapM fun _ => only_bind (calm_signed ..) fun _ => only_map _ (only_ite (calm_signed ..) trivial))
theorem calm_answer (x : Vault G) : Only Calm' (x.answer false) ∨ ∃ y u, x = .sec y u ∧ Sec.Hashes y := by
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l | ⟨h, P, F, links, rounds⟩
  · exact .inl (calm_bare _)
  · exact .inl (only_map _ (calm_bare _))
  · exact .inl (only_map _ (calm_bare _))
  · exact .inl (calm_bare _)
  · exact .inl (calm_bare _)
  · refine .inl ?_
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (only_mapM fun j => only_seq (only_map _ (calm_arc ..)) (calm_arc ..)) fun _ => ?_
      refine only_ite (only_bind (only_mapM fun _ => calm_safely rfl) fun _ => ?_) (only_bind (only_pure _) fun _ => ?_)
      all_goals
        rcases l.wide with _ | x
        exacts [calm_bare _, calm_wide ..]
    · exact only_ite (only_bind (calm_round ..) fun _ => calm_bare _) (calm_bare _)
  · refine .inl ?_
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (calm_bare _) fun y => ?_
      split
      exacts [only_seq (only_map _ (calm_seeds ..)) (calm_keys ..), trivial]
    · trivial
  · exact .inl (calm_seeds ..)
  · by_cases h : Sec.Hashes x
    exacts [.inr ⟨_, _, rfl, h⟩, .inl ⟨h, fun _ => trivial⟩]
  · exact .inl (only_bind (calm_round ..) fun _ => calm_bare _)
  · exact .inl (calm_bare _)
  · exact .inl (calm_repad ..)
  · exact .inl (only_bind (only_mapM fun _ => only_map _ (calm_bare _)) fun _ => only_map _ (calm_safely rfl))
theorem calls_host (x : Vault G) (σ : Mach G) : Law.Calls watch (hostM k x σ) 1 ∨ Vault.isOra x := by
  rcases calm_answer x with h | ⟨y, u, rfl, h⟩
  · exact .inl (calls_only (only_map _ (only_serve (only_low k) h _)) 1)
  · cases y <;> first | exact h.elim | exact .inr rfl | exact .inl ⟨le_rfl, fun _ => trivial⟩
theorem host_ora (x : Vault G) (σ : Mach G) (h : Vault.isOra x) :
    ∃ f, hostM k x σ = (·, σ) <$> f ∧ Law.Plain (fun _ => true) f 1 := by
  have same (x : Vault G) (y) (u : σ.2.Places σ.1.1 σ.1.2.1 x y) (v : σ.2.Steps σ.1.1 x) :
      ({ σ.2 with misplaced := σ.2.misplaced || decide (¬ σ.2.Places σ.1.1 σ.1.2.1 x y),
                  misstep := σ.2.misstep || decide (¬ σ.2.Steps σ.1.1 x) } : Watch G) = σ.2 := by simp [u, v]
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | ⟨f | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, free⟩ | _ <;> try cases h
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
        · exact one _
        · split
          exacts [one _, ⟨rfl, Nat.one_pos, fun _ => trivial⟩]
      · rw [HiddenStore.ask]; split
        exacts [one _, ⟨rfl, Nat.one_pos, fun _ => trivial⟩]
end MoulinHelped.Adaptive.OnBytes.Linking.Mch
