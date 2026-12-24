import Refine.Serac.Proof.History.Memory
import Refine.Serac.Proof.Joined
/-! # The history of a holder -/
noncomputable section
namespace Refine.Serac.Proof.Past
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical Memory
open serac.party (Party)
open Refine.SeedEngine.Batch (Aligns)
open Common (Bytes)
variable [X : serac.Ext] {aes : Cipher} {P P' : Party}

/-- The digests that a call logs. -/
def ends (P : Party) : Call → List Bytes
  | .verdict _ => P.work.toList.map fun w => bytes (runOf w.1).g.val
  | _ => []
/-- What a call other than sign does to names and counts: n holds the new attempts and the new batches. -/
def Did (P : Party) (N : List Bytes) (n : ℕ × ℕ) (P' : Party) : Prop :=
  Grew N (memory id P.pool) (memory id P'.pool) ∧ P'.used.1.val = P.used.1.val + n.1 ∧ P'.used.2 = P.used.2 ∧
    P'.batches.val = min (P.batches.val + n.2) (2 ^ 64 - 1)
omit X in
theorem no_more (x : U64) : x.val = min (x.val + 0) (2 ^ 64 - 1) := by have : x.val < 2 ^ 64 := x.bv.isLt; omega
omit X in
theorem did_with {Q m N} (h : With Q P' m) (u : Q.used = P.used) (g : Grew N (memory id P.pool) m) (v : Q.batches = P.batches := by rfl) :
    Did P N 0 P' := by
  obtain ⟨e, hm, -⟩ := h
  have : P'.used = P.used := by rw [e]; exact u
  have b : P'.batches = P.batches := by rw [e]; exact v
  exact ⟨hm ▸ g, by rw [this]; rfl, by rw [this], by rw [b]; exact no_more _⟩
omit X in
theorem did_same {N} : Did P N 0 P := ⟨(Under.refl _).grew, rfl, rfl, no_more _⟩
omit X in
theorem did_failed {N} (h : Failed P P') : Did P N 0 P' := did_with h rfl (under_of (ok := fun _ => True) (fail_below _)).grew
omit X in
theorem after {α : Type} {m : Result (α × Party)} {Q : Party → Prop} (h : m ⦃ r => Q r.2 ⦄) (e : (·.2) <$> m = .ok P') : Q P' := by
  obtain ⟨R, e', q⟩ := Joined.second h
  cases Result.ok_injective (e.symm.trans e'); exact q
omit X in
theorem after' {m : Result Party} {Q : Party → Prop} (h : m ⦃ Q ⦄) (e : m = .ok P') : Q P' := by rwa [e, spec_ok] at h
omit X in
theorem holdNonces_grew {S pool g l y} (e : holdNonces P S pool g l = some y) : Grew [g] (memory id P.pool) y.2 := by
  unfold holdNonces at e
  dsimp only at e
  split at e
  · cases e
    refine ⟨fun x hx => ?_, fun _ => .inl, fun _ => .inl, fun _ => .inl, fun a ha x hx => .inl ⟨a, ha, hx⟩⟩
    simp only [names, List.map_append, List.mem_append, List.map_map] at hx
    exact hx.imp_right fun c => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 c; simp
  split at e
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact (Under.refl _).grew
  · cases e; exact (Under.refl _).grew
omit X in
theorem holdKits_grew {S g l β y} (e : holdKits P S g l β = some y) : Grew [g] (memory id P.pool) y.2 := by
  have one {m m' : Memory pool.Flight} (a : m'.items = m.items) (b : m'.attempts = m.attempts) (c : ∀ x ∈ m'.kits, x ∈ m.kits ∨ x.1.1 = g)
      (d : ∀ x ∈ m'.pools, x ∈ m.pools ∨ x.1 = g) : Grew [g] m m' :=
    ⟨fun x hx => .inl (by rwa [names, a] at hx), fun x hx => (c x hx).imp_right (by simp), fun x hx => .inl (by rwa [keys, b] at hx),
      fun x hx => (d x hx).imp_right (by simp), fun z hz x hx => .inl ⟨z, b ▸ hz, hx⟩⟩
  have kits {k : List (NunatakCores.Ident × items.Kit)} (x : NunatakCores.Ident × items.Kit)
      (hx : x ∈ k ++ l.zipIdx.reverse.map fun x => ((g, x.2), x.1)) : x ∈ k ∨ x.1.1 = g :=
    (List.mem_append.1 hx).imp_right fun c => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 c; rfl
  have pools {k : List (Bytes × ℕ × items.Blinds)} (x : Bytes × ℕ × items.Blinds) (hx : x ∈ k ++ [(g, S, β)]) : x ∈ k ∨ x.1 = g := (List.mem_append.1 hx).imp_right fun c => by simp at c; rw [c]
  unfold holdKits at e
  dsimp only at e
  split_ifs at e
  · cases e; exact one rfl rfl kits pools
  · cases e; exact one rfl rfl kits fun _ => .inl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact one rfl rfl (fun _ => .inl) pools
  · cases e; exact (Under.refl _).grew

variable (W : Words64) (A : Aes inferInstance aes) (L : Aligns inferInstance) (h : Holder aes P)
include W A L h
theorem verdict_did (b) (wet : (Call.verdict b).Wet aes P) : Party.verdict P b ⦃ r => Did P (ends P (.verdict b)) 0 r.2 ⦄ := by
  obtain ⟨on, neat⟩ := Joined.joined_holds.2.1 W aes A L
  have t := neat P h
  obtain ⟨f, -, -, -, -, -, F⟩ := on P h
  have R := rounds_holds W P b f
  rcases w : P.work with _ | ⟨B, o⟩
  · exact spec_mono (R.2.2.1 w).2.1 fun ⟨_, Q⟩ hx => (show Q = P from hx.2) ▸ did_same
  have V := (R.2.2.2 B o w).2.2
  replace F := (F _ w b).2
  have c := wet _ w
  obtain ⟨runs, -, -⟩ := f.work _ w
  rw [w] at t
  simp only [ends, w, Option.toList_some, List.map_cons, List.map_nil]
  cases B with
  | Attempts B =>
    obtain ⟨⟨y, pr, -, a, ea⟩, fit⟩ := F
    obtain ⟨x, e, -⟩ := spec_imp_exists ((attemptsSteps_holds W _ B y b f.share pr).2.2 a ea)
    cases x with
    | Err _ => exact spec_mono (V _ e) fun ⟨_, _⟩ k => did_failed k.2
    | Ok made =>
      obtain ⟨fm, g⟩ := fit made e
      have V := V _ e
      dsimp only at V
      split at V
      · exact spec_mono V fun ⟨_, _⟩ k => did_failed k.2
      exact spec_mono (V fm) fun ⟨_, _⟩ k => did_with k.2 rfl (g ▸ pass_grew t fm)
  | Nonces B =>
    obtain ⟨a, ea⟩ := F.2.2.1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((noncesSteps_holds W _ B b f.share F.1).2.2 a ea)
    rcases x with ⟨g, l⟩ | _
    swap
    · exact spec_mono (V _ e) fun ⟨_, _⟩ k => did_failed k.2
    obtain ⟨fm, eg⟩ := F.2.2.2 _ e
    obtain ⟨n, pool, eo⟩ : ∃ n pool, o.task = .Nonces n pool := by
      revert runs; cases o.task <;> intro runs
      exacts [runs.elim, ⟨_, _, rfl⟩, runs.elim]
    have V := V _ e
    dsimp only at c eg V
    split at V
    · exact spec_mono V fun ⟨_, _⟩ k => did_failed k.2
    rw [eo] at c
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (c _ e)
    exact spec_mono (V fm n pool y eo ey) fun ⟨_, _⟩ k => did_with k.2 rfl (eg ▸ holdNonces_grew ey)
  | Kits B =>
    obtain ⟨a, ea⟩ := F.2.2.1
    obtain ⟨x, e, -⟩ := spec_imp_exists ((kitsSteps_holds W P.share B b f.share.group.row F.1).2.2 a ea)
    rcases x with ⟨g, l, β⟩ | _
    swap
    · exact spec_mono (V _ e) fun ⟨_, _⟩ k => did_failed k.2
    obtain ⟨fm, eg⟩ := F.2.2.2 _ e
    have V := V _ e
    dsimp only at c eg V
    split at V
    · exact spec_mono V fun ⟨_, _⟩ k => did_failed k.2
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (c _ e)
    exact spec_mono (V fm y ey) fun ⟨_, _⟩ k => did_with k.2 rfl (eg ▸ holdKits_grew ey)
theorem step_did (b) (wet : (Call.step b).Wet aes P) : Party.step P b ⦃ r => Did P [] 0 r.2 ⦄ := by
  obtain ⟨on, -⟩ := Joined.joined_holds.2.1 W aes A L
  obtain ⟨f, -, -, -, -, -, F⟩ := on P h
  have R := rounds_holds W P b f
  rcases w : P.work with _ | ⟨B, o⟩
  · exact spec_mono (R.2.2.1 w).1 fun ⟨_, Q⟩ hx => (show Q = P from hx.2) ▸ did_same
  replace F := (F _ w b).2
  have d := wet _ w
  obtain ⟨⟨x, B'⟩, ex⟩ : ∃ x, stepOf P b B = .ok x := by
    cases B with
    | Attempts B =>
      obtain ⟨⟨y, pr, r, -⟩, -⟩ := F
      obtain ⟨a, ea⟩ := (r d).1
      obtain ⟨x, e, -⟩ := spec_imp_exists ((attemptsSteps_holds W _ B y b f.share pr).2.1 _ a ea)
      exact ⟨_, by rw [stepOf, e, Joined.map_of]⟩
    | Nonces B =>
      obtain ⟨a, ea⟩ := (F.2.1 d).1
      obtain ⟨x, e, -⟩ := spec_imp_exists ((noncesSteps_holds W _ B b f.share F.1).2.1 _ a ea)
      exact ⟨_, by rw [stepOf, e, Joined.map_of]⟩
    | Kits B =>
      obtain ⟨a, ea⟩ := (F.2.1 d).1
      obtain ⟨x, e, -⟩ := spec_imp_exists ((kitsSteps_holds W P.share B b f.share.group.row F.1).2.1 _ a ea)
      exact ⟨_, by rw [stepOf, e, Joined.map_of]⟩
  refine spec_mono ((R.2.2.2 B o w).2.1 x B' ex) fun ⟨r, Q⟩ ⟨_, k⟩ => ?_
  cases x with
  | Err _ => exact did_failed k
  | Ok out => rw [show Q = _ from k.1]; exact ⟨(Under.refl _).grew, rfl, rfl, no_more _⟩
theorem join_did (fresh b) (wet : (Call.join fresh b).Wet aes P) :
    Party.join P fresh b ⦃ r => Did P [] (if P.work = none then r.2.work.elim 0 fun w => (named w.2).length else 0,
      if P.work = none ∧ r.2.work ≠ none then 1 else 0) r.2 ⦄ := by
  obtain ⟨on, -⟩ := Joined.joined_holds.2.1 W aes A L
  obtain ⟨f, -, -, -, starts, -⟩ := on P h
  have J := (joins_holds W P f).2 fresh b wet
  rcases e : admitted P (bytes b.val) with why | ⟨s, q, o, places⟩ <;> rw [e] at J
  · refine spec_mono J fun ⟨_, Q⟩ hx => ?_
    obtain rfl : Q = P := hx.2
    rw [if_neg (and_not_self (a := Q.work = none))]
    split
    · rename_i c; rw [c]; exact did_same
    · exact did_same
  obtain ⟨-, at', ea, -, x, ex⟩ := starts _ s q o places fresh e
  have idle : P.work = none := by
    unfold admitted at e
    obtain ⟨_, -, e⟩ := Signing.bind_ok e
    obtain ⟨_, c, e⟩ := Signing.bind_ok e
    simpa using Signing.need_ok c
  refine spec_mono (J at' x ea ex) fun ⟨r, Q⟩ k => ?_
  rw [if_pos idle]
  rcases x with ⟨B, out⟩ | why
  · obtain ⟨-, k0, kb, k1, k2, -⟩ := k
    dsimp only at k0 kb k1 k2 ⊢
    have e1 : Q.work = some (B, o) := by rw [k1]
    have e2 : Q.used.2 = P.used.2 := by rw [k1]
    exact ⟨k2 ▸ (under_of (lock_below _ places)).grew, by rw [e1]; exact k0, e2, by rw [if_pos ⟨idle, by simp [e1]⟩]; exact kb⟩
  · rw [show Q = _ from k.2.1]
    dsimp only
    rw [if_neg (and_not_self (a := P.work = none)), idle]; exact ⟨(Under.refl _).grew, rfl, rfl, no_more _⟩
theorem sign_did {Ap b} (wet : (Call.sign Ap b).Wet aes P) (e : (Call.sign Ap b).run P = .ok P') :
    ∃ x ∈ Signing.signs P Ap (secretsOf aes P) (bytes b.val), Counts ⟨memory flying P.pool, P.used.2.val, false⟩ x.2 ∧
      memory flying P'.pool = x.2.mem ∧ P'.used.2.val = x.2.releases ∧ P'.used.1 = P.used.1 ∧ P'.batches = P.batches := by
  obtain ⟨on, neat⟩ := Joined.joined_holds.2.1 W aes A L
  have t := neat P h
  obtain ⟨f, -, ds, -⟩ := on P h
  obtain ⟨⟨x, σ⟩, es⟩ := Option.isSome_iff_exists.1 wet.2
  refine ⟨_, es, signs_counts (((staysTidy_holds P).1 _).2 t) es, after (Q := fun Q => memory flying Q.pool = σ.mem ∧ Q.used.2.val = σ.releases ∧
    Q.used.1 = P.used.1 ∧ Q.batches = P.batches) (spec_mono (((signsAll_holds W).1 P f).2 Ap _ b x σ ds wet.1 es) fun ⟨r, Q⟩ ⟨_, hm, u, _, k⟩ => ⟨hm, u, ?_⟩) e⟩
  dsimp only at k ⊢
  rw [k]; exact ⟨rfl, rfl⟩
/-- What a call does to names, counts and the log. -/
theorem call_did (l : Log) {c : Call} (wet : c.Wet aes P) (e : c.run P = .ok P') (h' : (memory id P'.pool).Apart) :
    let l' := c.logs aes P P' l
    Grew (ends P c) (memory id P.pool) (memory id P'.pool) ∧ P'.used.1.val + l.joined = P.used.1.val + l'.joined ∧
    (∃ n, l'.batches = l.batches + n ∧ P'.batches.val = min (P.batches.val + n) (2 ^ 64 - 1)) ∧
    ∃ E, l'.erased = E ++ l.erased ∧ E.Nodup ∧ (∀ x ∈ E, x ∈ (memory id P.pool).names ∧ x ∉ (memory id P'.pool).names) ∧
      P'.used.2.val ≤ P.used.2.val + E.length ∧ P.used.2.val + E.length + l.lost ≤ P'.used.2.val + l'.lost := by
  obtain ⟨on, neat⟩ := Joined.joined_holds.2.1 W aes A L
  have t := neat P h
  obtain ⟨f, -⟩ := on P h
  have R := rounds_holds W P (Slice.new U8) f
  have plain {N n} {l' : Log} (d : Did P N n P') (a : l'.joined = l.joined + n.1) (b : l'.erased = l.erased) (c : l'.lost = l.lost)
      (z : l'.batches = l.batches + n.2 := by rfl) :
      Grew N (memory id P.pool) (memory id P'.pool) ∧ P'.used.1.val + l.joined = P.used.1.val + l'.joined ∧
      (∃ n, l'.batches = l.batches + n ∧ P'.batches.val = min (P.batches.val + n) (2 ^ 64 - 1)) ∧
      ∃ E, l'.erased = E ++ l.erased ∧ E.Nodup ∧ (∀ x ∈ E, x ∈ (memory id P.pool).names ∧ x ∉ (memory id P'.pool).names) ∧
        P'.used.2.val ≤ P.used.2.val + E.length ∧ P.used.2.val + E.length + l.lost ≤ P'.used.2.val + l'.lost :=
    ⟨d.1, by rw [d.2.1, a]; omega, ⟨_, z, d.2.2.2⟩, [], b, .nil, by simp, by rw [d.2.2.1]; rfl, by rw [d.2.2.1, c]; rfl⟩
  cases c with
  | salt fresh b =>
    obtain ⟨⟨s, k⟩, es⟩ := Joined.salted_returns P fresh
    refine plain (n := 0) (after (spec_mono ((joins_holds W P f).1 fresh b s k es) fun ⟨r, Q⟩ x => ?_) e) rfl rfl rfl
    change if _ then _ else if _ then _ else _ at x
    split at x
    · exact x.2 ▸ did_same
    split at x
    · exact x.2 ▸ did_same
    cases s <;> exact did_with x.2 rfl (Under.grew (List.foldlRecOn (motive := Under _) _ _ (.refl _) fun _ u x _ => u.trans (under_of (dropNamed_below _ x))))
  | join fresh b =>
    exact plain (after (Q := fun Q => Did P [] (if P.work = none then Q.work.elim 0 fun w => (named w.2).length else 0,
        if P.work = none ∧ Q.work ≠ none then 1 else 0) Q)
      (join_did W A L h fresh b wet) e) rfl rfl rfl
  | step b => exact plain (after (step_did W A L h b wet) e) rfl rfl rfl
  | verdict b => exact plain (after (verdict_did W A L h b wet) e) rfl rfl rfl
  | abandon => exact plain (did_failed (after' R.1 e)) rfl rfl rfl
  | discard => exact plain (did_with (after' R.2.1 e) rfl (under_of (ok := fun _ => True) (empty_below _)).grew) rfl rfl rfl
  | withdraw => exact plain (did_with (after' ((signsAll_holds W).1 P f).1 e) rfl (under_of (closeFlights_below _)).grew) rfl rfl rfl
  | admit sets =>
    have x := (after' ((starts_holds W).2.2.1 P sets) e).1
    exact plain (n := 0) (by rw [x]; exact ⟨(Under.refl _).grew, rfl, rfl, no_more _⟩) rfl rfl rfl
  | sign Ap b =>
    obtain ⟨x, ex, ⟨u, c1, c2, c3⟩, hm, r, k, kb⟩ := sign_did W A L h wet e
    rw [← hm, memory_eq_map flying, memory_eq_map flying] at u
    have n := nonces_left u.unmap t.apart h'
    have n1 : x.2.mem.nonces = (memory id P'.pool).nonces := by rw [← hm]; rfl
    have n2 : (memory flying P.pool).nonces = (memory id P.pool).nonces := rfl
    dsimp only at c1 c2 c3
    rw [n1, n2] at c2 c3
    refine ⟨u.unmap.grew, by rw [k]; rfl, ⟨0, rfl, by rw [kb]; exact no_more _⟩, _, rfl, (t.apart.1.sublist (List.filter_sublist.map _)).filter _, fun y hy => ?_, by omega, ?_⟩
    · obtain ⟨a, b⟩ := List.mem_filter.1 hy
      exact ⟨(List.filter_sublist.map _).subset a, by simpa using b⟩
    simp only [Call.logs]
    split
    · omega
    rename_i g
    have ok : x.2.failed = false := by
      by_contra z
      exact g ⟨x, ex, by simpa using z, fun y hy => z (signs_ok (((staysTidy_holds P).1 _).2 t)
        (show Signing.signs P Ap (secretsOf aes P) (bytes b.val) = some (.ok y, x.2) by rw [← hy]; exact ex))⟩
    have := c3 ok
    omega
omit W A L h

omit X in
theorem logs_digests (l : Log) (c : Call) : (c.logs aes P P' l).digests = ends P c ++ l.digests := by cases c <;> rfl
/-- What holds of the newest state, the earlier ones and the log. -/
structure Told (aes : Cipher) (P : Party) (past : List Party) (l : Log) : Prop where
  holder : Holder aes P
  known : Known l.digests (memory id P.pool) ∧ ∀ R ∈ past, ∀ x ∈ (memory id R.pool).held, x.2.1 ∈ l.digests
  away : ∀ later Q earlier, past = later ++ Q :: earlier → ∀ R ∈ earlier, ∀ x ∈ (memory id R.pool).held,
    x ∉ (memory id Q.pool).held → x ∉ (memory id P.pool).held
  joined : P.used.1.val = l.joined
  erased : l.erased.Nodup ∧ ∀ x ∈ l.erased, x ∉ (memory id P.pool).names ∧ x.1 ∈ l.digests
  count : P.used.2.val ≤ l.erased.length ∧ l.erased.length ≤ P.used.2.val + l.lost
  batches : P.batches.val = min l.batches (2 ^ 64 - 1)
theorem history_holds : History := fun W aes A L P past l h => by
  suffices ∀ s l, Story aes s l → ∀ P past, s = P :: past → Told aes P past l from
    let t := this _ l h P past rfl; ⟨t.holder, t.away, t.joined, t.erased.1, fun x hx => (t.erased.2 x hx).1, t.count.1, t.count.2, t.batches⟩
  intro s l h
  induction h with
  | new share keys P hs hk e =>
    rintro _ _ ⟨⟩
    have := (starts_holds W).2.1 share keys hs hk
    rw [e, spec_ok] at this
    obtain ⟨-, -, -, -, -, m, u1, u2, u3, -⟩ := this
    exact ⟨.new share keys P hs hk e, ⟨m ▸ (Under.refl _).grew, by simp⟩, by simp, u1, by simp, by simp [u2], by simp [u3]⟩
  | call P past l c P' _ wet nd e ih =>
    rintro _ _ ⟨⟩
    have t := ih P past rfl
    rw [logs_digests] at nd
    have apart := (List.nodup_append.1 nd).2.2
    have hold : Holder aes P' := .call P c P' t.holder wet e
    obtain ⟨g, j, ⟨n, b1, b2⟩, E, e1, e2, e3, e4, e5⟩ := call_did W A L t.holder l wet e ((Joined.joined_holds.2.1 W aes A L).2 P' hold).apart
    have stay {x} (a : x.2.1 ∈ l.digests) (b : x ∉ (memory id P.pool).held) : x ∉ (memory id P'.pool).held :=
      fun c => (g.held x c).elim b fun d => apart _ d _ a rfl
    refine ⟨hold, ⟨logs_digests l c ▸ t.known.1.grew g, fun R hR x hx => logs_digests l c ▸ List.mem_append_right _ ?_⟩, fun later Q earlier eq R hR x hx no => ?_,
      by have := t.joined; omega, ⟨e1 ▸ List.nodup_append.2 ⟨e2, t.erased.1, fun a ha b hb c => (t.erased.2 b hb).1 (c ▸ (e3 a ha).1)⟩, fun x hx => ?_⟩,
      ⟨by rw [e1, List.length_append]; have := t.count.1; omega, by rw [e1, List.length_append]; have := t.count.2; omega⟩,
      by rw [b1, b2, t.batches]; omega⟩
    · rcases List.mem_cons.1 hR with rfl | hR
      exacts [t.known.1.held x hx, t.known.2 R hR x hx]
    · cases later with
      | nil => cases eq; exact stay (t.known.2 R hR x hx) no
      | cons _ later =>
        cases eq
        exact stay (t.known.2 R (by simp [hR]) x hx) (t.away later Q earlier rfl R hR x hx no)
    · rw [logs_digests]
      rcases List.mem_append.1 (e1 ▸ hx) with c | c
      · exact ⟨(e3 x c).2, List.mem_append_right _ ((t.known.1.names x (e3 x c).1).resolve_left (by simp [names]))⟩
      · exact ⟨fun d => (g.names x d).elim (t.erased.2 x c).1 fun k => apart _ k _ (t.erased.2 x c).2 rfl, List.mem_append_right _ (t.erased.2 x c).2⟩

end Refine.Serac.Proof.Past
