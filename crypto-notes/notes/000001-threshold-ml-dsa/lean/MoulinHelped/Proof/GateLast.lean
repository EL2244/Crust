import MoulinHelped.Proof.CallLateForm
import MoulinHelped.Proof.Fast.CallGateLast
import MoulinHelped.Proof.GateDoor
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.Fast.CallWire
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {K : Party G → Party G → ℕ} {key : KeyInfo × List Bytes} {t : Task G} {i : Party G} {n : ℕ × ℕ}
  {φ : β → Option ReadyBatch} {Fr : St G → Prop} {S : Finset (Party G)}

def Closed (S : Finset (Party G)) (l : Link G) (K : Party G → Party G → ℕ) (φ : β → Option ReadyBatch) (R : (Party G → OutputShares) → Prop) (Fr : St G → Prop) (m : CoordRuns G)
    (z : St G) : Finding G ⊕ Option β × Link G × (Party G → ℕ) → Prop
  | .inl y => Right l.task y m S
  | .inr (b, l', c) => ∃ o, R o ∧ Lined l.task (fun j => Function.update (o j) .part 0) ∧ Fr z ∧ ∀ b' ∈ b, l'.task = l.task ∧ l'.party = l.party ∧
      17 ≤ l'.n ∧ l'.attempts = l.attempts ∧ (l.attempts = 0 → l'.live = l.live) ∧ ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧
        (Idle l' K j (PostCommit.points o ⟨l.task, []⟩ j (.done (φ b'))) (c j) (φ b') z ∨ j ∈ l.task.signers ∧ Idle l' K j (o j) (c j) none z)
variable (F : Facts) (ok : k.Ok) (law : Lawful g)
include F ok law
omit law in
theorem last_rule {l : Link G} {b : Option β} {v x c e R q m z} (bt : Batch l.task) (ov : Over l.task S) (big : 17 ≤ l.n)
    (door : Door k g S key l K v x false false c e R True Fr q m z)
    (done : ∀ o, R o → Lined l.task (fun j => Function.update (o j) .part 0) → ∀ b' ∈ b, ∀ j ∈ l.task.parties \ G.corrupt,
      (q j).run (oras g) = .done (φ b'))
    (stock : ∀ b' ∈ b, (φ b').isSome ∧ l.attempts = 0) :
    Gives k g (lastReply (S.sort (· ≤ ·)) b l v x c) m z fun y m' z' => Bad g key z' ∨ Le m m' ∧ Closed S l K φ R Fr m' z' y := by
  refine Gives.bind (Gives.mono door fun y m' z' ⟨le, _, _, o, said, ho, hd, raw, good⟩ => Gives.pure ((good (.inl trivial)).imp_right
    fun ⟨ln, fz⟩ => ⟨le, ?_⟩))
  have like {l' l'' : Link G} (u : Like l l') (t : l''.task = l'.task) (p : l''.parts = l'.parts) (r : l''.sid = l'.sid) (d : l''.digest = l'.digest)
      (nu : l''.ditherSalt = l'.ditherSalt) (a : l''.audited = l'.audited) (n : l''.n = l'.n) (s : l''.start = l'.start) (tr : l''.attempts = l'.attempts)
      (sh : l''.fast = l'.fast) : Like l l'' :=
    ⟨t.trans u.t, p.trans u.parts, r.trans u.rid, d.trans u.dg, nu.trans u.nu, a.trans u.audited, n.trans u.n, s.trans u.start,
      tr.trans u.tries, sh.trans u.short⟩
  have pr (j) (hj : j ∈ l.task.parties \ G.corrupt) (d) (e : said j = some d) : Blames l.task j (some d) S ∨ d.length ≠ 1 := by
    rcases (raw j hj).2 with h | h | ⟨l', e', x, h1, ⟨a, -, -, -, -, h2⟩, h3, -⟩
    · rw [h.1] at e; cases e
    · exact .inl (e ▸ h.1)
    refine .inr ?_
    cases x
    case sent b =>
      obtain ⟨-, p, w, e''⟩ := h3
      cases e.symm.trans e''
      exact (F.parses G g _ l' l' _ p ok.1 (h1.like.t ▸ bt) rfl rfl rfl (h1.like.t ▸ h1.seat ▸ (mem_sdiff.1 hj).1) w).2
    case complaint =>
      revert h2
      cases (q j).run (oras g) <;> intro h <;> dsimp only at h <;> (try split_ifs at h) <;> exact nomatch h.1
    all_goals cases e.symm.trans h3.2; simp
  have pairs_ok := pairs_right (fits := fun _ _ => True) ok bt ov hd pr
  rcases b with _ | b'
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    split_ifs with hf
    · exact ⟨nofun, pairs_ok, ⟨List.nodup_nil, nofun⟩, nofun⟩
    · exact ⟨o, ho, ln, fz, nofun⟩
  obtain ⟨sb, tr⟩ := stock b' rfl
  have went (j) (hj : j ∈ l.task.parties \ G.corrupt) := done o ho ln b' rfl j hj
  have helper (j) (hj : j ∈ (helpers l).task.parties \ G.corrupt) :
      (said j = none ∧ j ∈ m'.2) ∨ Blames l.task j (said j) S ∨ ∃ d, said j = some d ∧ d.length ≠ 1 ∧ Fits l j d := by
    obtain ⟨hj₁, hk⟩ := (helpers_old bt).1 (mem_sdiff.1 hj).1
    have hj' : j ∈ l.task.parties \ G.corrupt := mem_sdiff.2 ⟨hj₁, (mem_sdiff.1 hj).2⟩
    rcases (raw j hj').2 with h | ⟨h, -⟩ | ⟨l', e', x, h1, ⟨a, -, -, -, -, h2⟩, h3, -⟩
    · exact .inl ⟨h.1, h.2.1⟩
    · exact .inr (.inl h)
    rw [went j hj'] at h2
    dsimp only at h2
    rw [if_pos ⟨sb, hk⟩] at h2
    obtain ⟨rfl, -⟩ := h2
    obtain ⟨-, p, w, e''⟩ := h3
    have fe : l'.fields = l.fields := by rw [Link.fields, Link.fields, h1.like.t, h1.like.n, h1.like.tries, if_pos tr, if_pos tr]
    obtain ⟨u1, u2⟩ := F.parses G g _ l l' _ p ok.1 bt h1.like.t h1.like.n fe (h1.seat ▸ hj₁) w
    refine .inr (.inr ⟨_, e'', u2, ?_⟩)
    show (parts l j (flat p)).isSome
    rw [← h1.seat, u1]; rfl
  have hz := Fast.CallGate.among_right (fits := Fits l) bt ov hd helper
  simp only [Option.isSome_some, if_true]
  split
  next hf =>
    have e0 : (sortMessages (helpers l) y.1 (Fits l) (S.sort (· ≤ ·))).misfit = none := hz.2.2
    show Right l.task { sortMessages (helpers l) y.1 (Fits l) (S.sort (· ≤ ·)) with disputes := _ } m' S
    simp only [Right, e0, Option.isSome_none, Bool.false_eq_true, if_false]
    exact ⟨hz.1, pairs_ok, hz.2.1, by simp⟩
  next hf =>
  refine ⟨o, ho, ln, fz, fun b₀ hb₀ => ?_⟩
  cases hb₀
  refine ⟨rfl, rfl, big, rfl, fun _ => rfl, fun j hj => ?_⟩
  obtain ⟨mem, h | ⟨⟨i, hi, e⟩, h⟩ | ⟨l', e', x, h1, ⟨a, a1, a2, a3, a4, h2⟩, h3, -⟩⟩ := raw j hj
  · by_cases hk : j ∈ l.task.signers
    · exact ⟨(h.2.2 trivial).1, .inr ⟨hk, (h.2.2 trivial).2⟩⟩
    refine absurd ?_ hf
    have hh : j ∈ (helpers l).task.partyList := mem_olds.2 ((helpers_old bt).2 ⟨(mem_sdiff.1 hj).1, hk⟩)
    have hw : y.1 j = none := by
      rcases (hd j (mem_sdiff.1 hj).1).1 with u | u | u
      exacts [u.1, ((mem_sdiff.1 hj).2 u).elim, u.trans h.1]
    refine .inr (.inr (.inl fun h0 => ?_))
    have : j ∈ (sortMessages (helpers l) y.1 (Fits l) (S.sort (· ≤ ·))).silent := List.mem_filter.2 ⟨hh, by simp [hw]⟩
    rw [show (sortMessages (helpers l) y.1 (Fits l) (S.sort (· ≤ ·))).silent = [] from h0] at this
    cases this
  · have mem : (said j).isSome → c j ∈ m'.1 := mem
    by_cases hk : j ∈ l.task.signers
    · exact ⟨mem (by rw [e]; rfl), .inr ⟨hk, h trivial⟩⟩
    refine absurd ?_ hf
    have hh : j ∈ (helpers l).task.partyList := mem_olds.2 ((helpers_old bt).2 ⟨(mem_sdiff.1 hj).1, hk⟩)
    rcases (hd j (mem_sdiff.1 hj).1).1 with u | u | u
    · refine .inr (.inr (.inl fun h0 => ?_))
      have : j ∈ (sortMessages (helpers l) y.1 (Fits l) (S.sort (· ≤ ·))).silent := List.mem_filter.2 ⟨hh, by simp [u.1]⟩
      rw [show (sortMessages (helpers l) y.1 (Fits l) (S.sort (· ≤ ·))).silent = [] from h0] at this
      cases this
    · exact ((mem_sdiff.1 hj).2 u).elim
    · refine .inr (.inl fun h0 => ?_)
      have := List.filterMap_eq_nil_iff.1 h0 j (mem_olds.2 (mem_sdiff.1 hj).1)
      rw [u, e] at this
      simp only [Option.bind_some, Option.map_eq_none_iff] at this
      have m2 := mem_erase.1 (mem_inter.1 hi).1
      exact List.find?_eq_none.1 this i ((List.Nodup.mem_erase_iff (sort_nodup ..)).2 ⟨m2.1, (mem_sort _).2 m2.2⟩) (by simp)
  · rw [went j hj] at h2
    dsimp only at h2
    obtain ⟨hx, h2⟩ := h2
    subst hx
    have mem : (said j).isSome → c j ∈ m'.1 := mem
    have own : a.own.2 = PostCommit.points o ⟨l.task, []⟩ j (.done (φ b')) := by
      rw [a4, went j hj]; rcases φ b' with _ | p <;> simp [PostCommit.points, a3]
    by_cases hc : (φ b').isSome = true ∧ j ∉ l.task.signers
    · rw [if_pos hc] at h3
      obtain ⟨p1, p, -, e''⟩ := h3
      exact ⟨mem (by rw [e'']; rfl), .inl (idle_of ⟨_, e', p1, ⟨like h1.like rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h1.seat, h1.keys, h1.at'⟩,
        a, a1, a2, a3, own, .inr h2⟩)⟩
    · rw [if_neg hc] at h3
      exact ⟨mem (by rw [h3.2]; rfl), .inl (idle_of ⟨_, e', h3.1, ⟨like h1.like rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h1.seat, h1.keys, h1.at'⟩,
        a, a1, a2, a3, own, .inr h2⟩)⟩

end MoulinHelped.ByteBlame.Road.Gate
