import RangeKeys.Proof.Goes
import RangeKeys.Proof.OuterFixed
/-! # Schedules as programs, and a whole run -/
noncomputable section
namespace RangeKeys.Progress
open Common ShortLived Witness Classical Finset Function
variable {G : Setting} {g : Oracles G} {a : Rho × Mat} {κ : Fin G.U} {α β : Type}

abbrev Player (G : Setting) := Prog (Move G) Move.Reply
abbrev Host (G : Setting) := (x : Move G) → State G → Prog _ (Below G) (x.Reply × State G)
def ask (κ : Fin G.U) (l : Party G) (x : Ask G) : Player G (Option x.Value) := call (Move.ask κ l x)
/-- Sends the requests of a schedule in turn. -/
def asks (κ : Fin G.U) : List (Turn G) → Player G Unit
  | [] => pure ()
  | t :: ts => ask κ t.1 t.2.1 >>= fun _ => asks κ ts
variable (H : Host G) (sk : Party G → G.Γ.SK)
/-- The run of a program under fixed functions. -/
def sem (g : Oracles G) (A : Mat) (p : Player G α) (s : State G) : PMF (α × State G) := fixed g ((p.serve H s).via (below A sk))
theorem sem_bind (p : Player G α) (f : α → Player G β) (s) :
    sem H sk g a.2 (p >>= f) s = (sem H sk g a.2 p s).bind fun r => sem H sk g a.2 (f r.1) r.2 := by
  simp only [sem, serve_seq, Common.via_bind, Witness.fixed_bind]
variable {H sk}
theorem sem_then {p : Player G α} {s x s'} (e : sem H sk g a.2 p s = .pure (x, s')) (f : α → Player G β) :
    sem H sk g a.2 (p >>= f) s = sem H sk g a.2 (f x) s' := by rw [sem_bind, e, PMF.pure_bind]
theorem sem_step {l x s} {p : Step G (Option x.Value × State G)} (e : H (.ask κ l x) s = p.via fun y => call (Sum.inl y)) :
    sem H sk g a.2 (ask κ l x) s = fixed (ans g a.2) p := by
  rw [sem, ask, serve_call, e, Common.via_via]
  exact fixed_via g (fun y => (congrArg (fixed g) (Common.via_call ..)).trans (fixed_real g a.2 y)) p
theorem sem_each {n : ℕ} {f : Fin n → Player G α} {v : Fin n → α} {s} (e : ∀ i, sem H sk g a.2 (f i) s = .pure (v i, s)) :
    sem H sk g a.2 (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, sem_then (e 0), sem_then (ih fun i => e i.succ)]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)
theorem sem_asks {ok : Ask G → Prop} (e : ∀ l x s, ok x → H (.ask κ l x) s = host a (.ask κ l x) s) {ts s s'}
    (r : Runs g a κ ts s s') (h : ∀ t ∈ ts, ok t.2.1) : sem H sk g a.2 (asks κ ts) s = .pure ((), s') := by
  induction r with
  | nil s => rfl
  | @cons l x y rest s s₁ s₂ hl h1 _ ih =>
    have : sem H sk g a.2 (ask κ l x) s = .pure (some y, s₁) :=
      (sem_step ((e l x s (h _ List.mem_cons_self)).trans (if_neg hl))).trans
        ((fixed_via g (fixed_real g a.2) _).symm.trans h1)
    exact (sem_then this _).trans (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
/-- Signatures on a string that parties may sign leave the state, and pass. -/
theorem sem_signs (well : SignsWell g) {k : Pairs G} (hk : ∀ i, k i ∈ (fixed g (G.Γ.keygen.via hash)).support)
    (e : ∀ i m s, H (.sign i m) s = host a (.sign i m) s) {n : ℕ} (who : Fin n → Party G) (m : Bytes) {s : State G}
    (may : ∀ i, s.MaySign (who i) m) :
    ∀ r ∈ (sem H (fun i => (k i).2) g a.2 (each n fun i => call (Move.sign (who i) m)) s).support, r.2 = s ∧
      ∀ i, ∃ σ, r.1 i = some σ ∧ Gives g ((G.Γ.verify (k (who i)).1 m σ).via hash) True := by
  induction n with
  | zero => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, sem_bind] at hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [sem, serve_call, e, host, if_pos (may 0), Common.via_map, Common.via_call, Hop.fixed_map] at hx
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    rw [sem_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e1, e2⟩ := ih (fun i => who i.succ) (fun i => may i.succ) y hy
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨e1, Fin.cases (well _ (hk _) m o ho) e2⟩
theorem keys_support {k : Pairs G} (hk : k ∈ (fixed g (each G.N fun _ => G.Γ.keygen.via hash)).support) (i) :
    k i ∈ (fixed g (G.Γ.keygen.via hash)).support := by
  rw [fixed_each', PMF.mem_support_iff, each_apply] at hk
  exact prod_ne_zero_iff.1 hk i (mem_univ i)
theorem sig_nonempty (well : SignsWell g) : Nonempty G.Γ.Sig :=
  let ⟨k, hk⟩ := (fixed g (G.Γ.keygen.via hash)).support_nonempty
  let ⟨o, ho⟩ := (fixed g ((G.Γ.sign k.2 []).via hash)).support_nonempty
  let ⟨σ, _⟩ := well k hk [] o ho; ⟨σ⟩
/-- The verifier passes a card whose honest vouches pass, with one signature that passes. -/
theorem passes_one {pub : Keys G} {f : Forgery G} {σ} (hs : f.sigs = [σ]) (hA : f.pk.A = a.2)
    (card : ∀ i, f.who i ∉ G.C → Gives g ((G.Γ.verify (pub (f.who i)) (G.str f.pk f.terms) (f.vouches i)).via hash) True)
    (sig : Gives g (accepts hash 55 f.pk f.msg σ) True) : ∀ ok ∈ (fixed g ((passes a pub f).via hash)).support, ok := by
  intro ok h
  simp only [passes, hs, List.mapM_cons, List.mapM_nil, Common.via_bind, Common.via_pure, via_each, via_accepts', Common.via_call,
    Witness.fixed_bind, show fixed g (accepts hash 55 f.pk f.msg σ) = _ from sig, PMF.pure_bind, Hop.fixed_pure] at h
  obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rw [(PMF.mem_support_pure_iff _ _).1 h]
  refine ⟨fun i hi => ?_, fun _ => hA, List.nodup_singleton _, by simp⟩
  rw [fixed_each', PMF.mem_support_iff, each_apply] at hv
  have := prod_ne_zero_iff.1 hv i (mem_univ i)
  rw [card i hi, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at this
  exact this ▸ trivial

theorem challenge_ball {mu ct : Bytes} {w1 c} (h : Gives g (challengeOf hash mu w1) (ct, c)) : ∃ o, c = sampleInBall o := by
  have : Leaves (fun r => ∃ o, r.2 = sampleInBall o) (challengeOf (hash (G := G)) mu w1) :=
    leaves_any _ fun _ => leaves_any _ fun o => Exists.intro o (by dsimp only)
  exact RangeKeys.fixed_leaves g this (ct, c) (by rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
theorem room_of {v B : ℕ} (h : (v + 1) * 2402 ≤ B) : (v + 1) * worst ≤ B * 2 ^ 32 := by
  rw [worst, ← mul_assoc]; exact Nat.mul_le_mul_right _ h
theorem runs_le {ts s s'} (r : Runs g a κ ts s s') : s.Le s' := by
  induction r with
  | nil => exact .refl _
  | @cons l x y _ s s₁ _ hl h1 _ ih =>
    have n := (RangeKeys.fixed_leaves g (leaves_via (act_next a s κ l x) (real a.2)) (some y, s₁)
      (by rw [h1]; exact (PMF.mem_support_pure_iff _ _).2 rfl)).le
    exact ⟨fun κ l => let p := n.proc κ l; let p' := ih.proc κ l
      ⟨fun _ _ e => p'.got _ _ (p.got _ _ e), fun _ e => p'.deal _ (p.deal _ e), fun _ e => p'.plan _ (p.plan _ e),
        fun _ e => p'.t _ (p.t _ e), fun _ _ e => p'.req _ _ (p.req _ _ e), fun _ _ e => p'.known _ _ (p.known _ _ e)⟩,
      fun _ _ e => ih.dealt _ _ (n.dealt _ _ e), fun _ e => ih.vouched _ (n.vouched _ e)⟩
attribute [local irreducible] sampleInBall PK.encode in
theorem reaches : Reaches := by
  intro G E w hG g a κ π v terms msg mu ct c well hk hn hon hsum hv hB s y W z h hmu hc n1 n2 n3
  obtain ⟨dealt, spare, ko, s₁, r₁, -, -, ready, ⟨who, may⟩, fresh⟩ := makesKey G E w hG g a κ π terms hk hon hsum
  obtain ⟨o, rfl⟩ := challenge_ball hc
  obtain ⟨no, zs, s₂, r₂, -, -, ready', last⟩ := answers G E w hG g a κ π s₁ v msg mu ct _ hn ready hv hmu hc fun l hl =>
    ⟨congrFun (fresh l hl).2.1 v, congrFun (fresh l hl).2.2 v, fun j =>
      (load_le (v := v) (o := o) (congrArg (update · v _) (fresh l hl).2.2) le_rfl j).trans (room_of hB)⟩
  obtain ⟨σ₀⟩ := sig_nonempty well
  let pk := PK.of a (image a.2 s)
  obtain ⟨ts, run⟩ : ∃ ts, ∀ {k : Pairs G}, sem (host a) (fun i => (k i).2) g a.2 (asks κ ts) .empty = .pure ((), s₂) :=
    ⟨_, sem_asks (ok := fun _ => True) (fun _ _ _ _ => rfl) (r₁.append r₂) fun _ _ => trivial⟩
  have grow := (runs_le r₂).vouched
  have sig : Gives g (accepts hash 55 pk msg ⟨ct, z, h⟩) True := (signs G g a κ π v msg mu ct _).2 hmu hc n1 n2 n3
  clear r₁ r₂ n1 n2 n3 hc hmu
  clear_value h z W
  refine ⟨fun _ => asks κ ts >>= fun _ => (each G.D fun i => call (Move.sign (who i) (G.str pk terms))) >>= fun o =>
    pure ⟨pk, terms, who, fun i => (o i).getD σ₀, msg, [⟨ct, z, h⟩]⟩, fun e he => ?_⟩
  simp only [play, Witness.fixed_bind] at he
  obtain ⟨k, hk, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨r, hr, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨ok, hok, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  rw [(PMF.mem_support_pure_iff _ _).1 he]
  replace hr : r ∈ (sem (host a) (fun i => (k i).2) g a.2 _ .empty).support := hr
  rw [sem_then run, sem_bind] at hr
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e1, e2⟩ := sem_signs well (keys_support hk) (fun _ _ _ => rfl) who _
    (fun i => ⟨(may i).1, (may i).2.imp_left (grow _)⟩) x hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have held : (κ, v) ∈ x.2.heldOn a pk msg := by
    rw [e1]
    have all : ∀ j ∉ G.C, (s₂.proc κ j).plan = some π ∧ (s₂.proc κ j).req v = some ⟨msg, mu, _⟩ := fun j hj =>
      ⟨(ready' j hj).1, by rw [last j hj]; exact update_self ..⟩
    have hl := (may 0).1
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (hv.trans_le (min_le_left _ _))⟩, who 0, π, _, _,
      ⟨(all _ hl).1, (all _ hl).2, quorum_all fun j hj => ⟨(all j hj).1, _, (all j hj).2, rfl, rfl⟩⟩, rfl, (ready' _ hl).2, rfl⟩
  have fin : ok := by
    refine passes_one (f := ⟨pk, terms, who, fun i => (x.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) (σ := ⟨ct, z, h⟩) rfl rfl
      (fun i _ => ?_) sig ok hok
    obtain ⟨σ, e3, e4⟩ := e2 i
    dsimp only
    rw [e3]; exact e4
  refine ⟨fin, rfl, rfl, rfl, rfl, held, fun f => ?_⟩
  have few : #(x.2.heldOn a pk msg) < 1 := f.2
  exact few.not_ge (card_pos.2 ⟨_, held⟩)
end RangeKeys.Progress
