import MoulinHelped.Adaptive.OnBytes.Witness.Spec
import Common.Hops.Proof.LawVia
import Common.Hops.Proof.LawVal
/-! # The keys of a host follow from its coins -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {β : Type} (g : (z : (Under k).Z) → (Under k).V z)

/-- The answer of the safe and ML-KEM to one call, at the table g. -/
def ev (x : SecretCall G) (s : Safe G) (r : Ring G) : PMF (x.Reply × Safe G × Ring G) := fixed g (raise ((Under k).host x (s, r)))
/-- The run of a program at the table g. -/
def evAll (p : Prog (SecretCall G) SecretCall.Reply β) (s : Safe G) (r : Ring G) : PMF (β × Safe G × Ring G) :=
  fixed g (raise (p.serve (Under k).host (s, r)))
theorem evAll_ask (x : SecretCall G) (f : x.Reply → Prog (SecretCall G) SecretCall.Reply β) (s r) :
    evAll g (.ask x f) s r = (ev g x s r).bind fun y => evAll g (f y.1) y.2.1 y.2.2 := by
  show fixed g (raise ((Under k).host x (s, r) >>= fun y => (f y.1).serve (Under k).host y.2)) = _
  erw [raise_bind, fixed_bind]; rfl
theorem evAll_sure {x : SecretCall G} {f : x.Reply → Prog (SecretCall G) SecretCall.Reply β} {s r y s' r'} (e : ev g x s r = .pure (y, s', r')) :
    evAll g (.ask x f) s r = evAll g (f y) s' r' := by rw [evAll_ask, e, PMF.pure_bind]
theorem sure_mem {x : SecretCall G} {f : x.Reply → Prog (SecretCall G) SecretCall.Reply β} {s r y s' r' b} (m : b ∈ (evAll g (.ask x f) s r).support)
    (e : ev g x s r = .pure (y, s', r')) : b ∈ (evAll g (f y) s' r').support := evAll_sure g e ▸ m
theorem ev_eq (x : SecretCall G) (s r) : ev g x s r = fixed g (raise ((fun y => (y.1.1, y.1.2, y.2)) <$>
    Prog.serve ((ring k false).inner (safe k true).V) (s.answer k true x) r)) := rfl
theorem next_eq (s : Safe G) (n : ℕ) (hp : s.pos + n ≤ 2 ^ 25) : s.next true n = pure (s.u.read s.pos n, { s with pos := s.pos + n }) := by
  simp only [Safe.next, Safe.room, if_neg (Nat.not_lt.2 hp), if_true]; rfl
theorem ev_source (h : Party G) (s r) : ev g (.source h) s r = (unif (Fin 64 → Fin 256)).bind fun v => .pure ((), { s with
    owner := some h, hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [⟨some h, s.hedge, some (List.ofFn v), []⟩]
    u := g (.inl (.inl (.g (label "source") (encode [List.ofFn v, s.hedge.1, le 8 s.hedge.2])))) }, r) := rfl
theorem ev_enc {h h' : Party G} {s : Safe G} {r : Ring G} (o : s.owner = some h) (hp : s.pos + 32 ≤ 2 ^ 25) (may : r.May k h h') :
    let c : MoulinMajority.Coins := ((s.u.read s.pos 32).getD · 0); let e := k.K.enc (k.K.gen (r.seeds h')).1 c
    ev g (.enc (.inl h')) s r = .pure (some (e.1, s.kems.length), { s with pos := s.pos + 32, kems := s.kems ++ [.inl r.made.length] },
      { r with made := r.made ++ [⟨h, h', e.1, List.ofFn e.2, List.ofFn c⟩] }) := by
  intro c e
  rw [ev_eq]
  simp only [Safe.answer, o, Option.elim, if_true, next_eq s 32 hp]
  show fixed g (raise (_ <$> Prog.bind (right (lower (Ring.answer k false (.enc h h' (some c)) r))) _)) = _
  simp only [Ring.answer, Ring.step, if_pos may]
  rfl
theorem ev_seed {s : Safe G} (r : Ring G) (hp : s.pos + 64 ≤ 2 ^ 25) : ev g .seed s r = .pure (s.names.length,
    { s with pos := s.pos + 64, names := s.names ++ [s.u.read s.pos 64], namesOf := s.namesOf ++ [s.owner] }, r) := by
  rw [ev_eq]
  simp only [Safe.answer, next_eq s 64 hp]
  rfl
theorem point_real (r : Ring G) (key y) : r.point false key y = (.inl key, y) := by
  simp [Ring.point, List.find?_eq_none.2]
theorem ev_pair {s : Safe G} {r : Ring G} (h ct n x y) {c a} (e : s.kems.getD n (.inr []) = .inl c) (m : r.made[c]? = some a) :
    ev g (.pair h ct n x y) s r = .pure (s.pairs.length, { s with
      pairs := s.pairs ++ [xor64 (g (.inr (.inl a.key, encode x))) (g (.inr (.inl (r.decaps k h ct), encode y)))], pairsOf := s.pairsOf ++ [some h] },
      { r with tried := r.tried ++ [(h, ct)] }) := by
  have e1 : Ring.answer k false (.mine c (encode x)) r = .ask (.inl a.key, encode x) fun u => .ret (u, r) := by
    simp only [Ring.answer, Ring.step, Ring.under, Bool.false_eq_true, false_and, if_false, point_real, m, Option.elim]; rfl
  have e2 : Ring.answer k false (.theirs h ct (encode y)) r =
      .ask (.inl (r.decaps k h ct), encode y) fun u => .ret (u, { r with tried := r.tried ++ [(h, ct)] }) := by
    have : r.made.findIdx? (fun c => decide (false = true ∧ c.host = h ∧ c.ct = ct)) = none := by simp
    simp only [Ring.answer, Ring.step, this, point_real]; rfl
  rw [ev_eq]
  simp only [Safe.answer, e, Sum.elim_inl]
  show fixed g (raise (_ <$> Prog.bind (right (lower (Ring.answer k false (.mine c (encode x)) r))) _)) = _
  rw [e1]
  show fixed g (raise (_ <$> Prog.bind (right (lower (Ring.answer k false (.theirs h ct (encode y)) r))) _)) = _
  rw [e2]
  rfl
theorem ev_run (s : Safe G) (r : Ring G) (n z) : ev g (.run n z) s r = .pure (s.names.length, { s with
    names := s.names ++ [Stream.read (g (.inl (.inl (.prf (s.pairs.getD n []) (label "run") (encode z))))) 0 64]
    namesOf := s.namesOf ++ [s.pairsOf.getD n none] }, r) := rfl
theorem reveal_none (coins) {s : Safe G} (a : ∀ x ∈ s.sources, x.coin ≠ none) : ∀ l : List ℕ, l.foldlM (Safe.reveal coins) s = pure s
  | [] => rfl
  | n :: l => by
    have : s.sources[n]?.filter (·.coin = none) = none := by
      cases e : s.sources[n]? with
      | none => rfl
      | some x => simpa using a x (List.mem_of_getElem? e)
    rw [List.foldlM_cons, Safe.reveal, this]
    exact reveal_none coins a l
theorem ev_fall {s : Safe G} (r : Ring G) (h a b) (all : ∀ x ∈ s.sources, x.coin ≠ none) : ∃ s' r', ev g (.fall h a b) s r =
    .pure (⟨r.seeds h, coinsOf s.sources h, ownedBy s.pairs s.pairsOf h, ownedBy s.names s.namesOf h⟩, s', r') := by
  refine ⟨{ s with pos := 2 ^ 25 }, { r with
    down := r.down ++ [h]
    shown := r.shown ++ (List.range r.made.length).filter fun n => n ∉ r.shown ∧ ∃ c ∈ r.made[n]?, c.sender = h ∨ c.host = h }, ?_⟩
  rw [ev_eq]
  simp only [Safe.answer, reveal_none _ all]
  rfl
theorem keysFromCoins : KeysFromCoins := by
  intro G k g h h' ct x y z pk s hp hh hr first (r : Option (Bytes × Leak) × Safe G × Ring G) hm
  have f : fixed g (raise ((Under k).first ())) =
      (unif (Party G → Dig)).bind fun v => .pure (fun i => (k.K.gen (v i)).1, ({} : Safe G), ({ seeds := v } : Ring G)) := rfl
  rw [f] at first
  obtain ⟨v, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 first
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 e)
  change r ∈ (evAll g (.ask (.source h) _) {} { seeds := v }).support at hm
  rw [evAll_ask, ev_source, PMF.bind_bind, PMF.mem_support_bind_iff] at hm
  obtain ⟨c, -, hm⟩ := hm
  rw [PMF.pure_bind] at hm
  dsimp only at hm
  change r ∈ (evAll g (.ask (.enc (.inl h')) _) _ _).support at hm
  replace hm := sure_mem g hm (ev_enc g (h := h) rfl (by norm_num) ⟨hp, hh, List.not_mem_nil, List.not_mem_nil, hr⟩)
  change r ∈ (evAll g (.ask .seed _) _ _).support at hm
  replace hm := sure_mem g hm (ev_seed g _ (by norm_num))
  change r ∈ (evAll g (.ask (.pair ..) _) _ _).support at hm
  replace hm := sure_mem g hm (ev_pair g _ _ _ _ _ rfl rfl)
  change r ∈ (evAll g (.ask (.run ..) _) _ _).support at hm
  replace hm := sure_mem g hm (ev_run g ..)
  change r ∈ (evAll g (.ask (.fall h [] []) _) _ _).support at hm
  replace hm := sure_mem g hm (ev_fall g _ h [] [] (by simp)).choose_spec.choose_spec
  replace hm := (PMF.mem_support_pure_iff _ _).1 hm
  subst hm
  refine ⟨_, _, List.ofFn c, rfl, by simp [coinsOf], rfl, rfl, ?_, ?_⟩
  · simp [ownedBy, Ring.decaps]
  · simp [ownedBy, Ring.decaps]
    rfl
end MoulinHelped.Adaptive.OnBytes.Witness
