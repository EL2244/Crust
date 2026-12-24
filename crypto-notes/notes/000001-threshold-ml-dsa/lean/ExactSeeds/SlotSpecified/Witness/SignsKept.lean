import ExactSeeds.SlotSpecified.Witness.WinsRun
import ExactSeeds.SlotBatch.Witness.PlayedMadeEngine
/-! # What a party stores comes from its first run, over any host that moves as the engine does -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Run engine inTurn)
open SeedEngine.Specified.Witness
open SeedEngine.Keyed.Proof (Inv IsFix dressed)
open Joined.Witness.Keygen (Kept Later Fresh Named Tagged One engine_later counts_kept put_same)
open Joined.Proof.Guess (leaves_any leaves_pure)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {σ : Type}
  {e : (c : S.E.Call) → σ → PMF (Call.Ans S.E c × σ)} {see : σ → S.E.Real} {J : σ → Prop}
/-- What holds of each step of the engine holds of each step of the host. -/
def Obeys (e : (c : S.E.Call) → σ → PMF (Call.Ans S.E c × σ)) (see : σ → S.E.Real) (J : σ → Prop) : Prop :=
  ∀ c s, J s → ∀ r ∈ (e c s).support, (IsFix c ∧ r.2 = s) ∨ ∀ P : (c : S.E.Call) → c.Ans × S.E.Real → Prop,
    (∀ c, Leaves (P c) (engine S.X c (see s))) → (∀ i n y y' v r, P (.reply i n y' v) r → P (.reply i n y v) r) → P c (r.1, see r.2)
theorem follows_of {put : S.E.Real → σ} {proj : σ → S.E.Real}
    (pe : ∀ x, proj (put x) = x) {Q : S.E.Program} (one : ∀ x y, S.X.parse x = some y → y.prog = Q) {g val z t k}
    (he : ∀ c x, Inv S.X x ∧ x.known.isSome → e c (put x) =
      (parties' (S := Z.top) S.X (filling Z.fill₀) g val z c x).map fun r => (r.1, put r.2))
    (A : SeedEngine.Specified.Witness.Acts S.X (filling Z.fill₀) e (fun s => dressed (proj s) t k)
      (fun s => ∃ x, (Inv S.X x ∧ x.known.isSome) ∧ s = put x) Q (SeedEngine.Specified.Witness.typed g)) :
    Obeys e (fun s => dressed (proj s) t k) fun s => ∃ x, (Inv S.X x ∧ x.known.isSome) ∧ s = put x := by
  rintro c _ ⟨x, hx, rfl⟩ r hr
  by_cases f : IsFix c
  · refine .inl ⟨f, ?_⟩
    obtain ⟨_, rfl⟩ := f
    rw [he _ x hx, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    rw [(PMF.mem_support_pure_iff _ _).1 hy]
  refine .inr fun P hP hr' => ?_
  have s := A.sim c _ ⟨x, hx, rfl⟩ f (fun Q' h => ?_) r hr
  · by_cases l : ∃ i n y v L, c = .reply i n y v ∧ x.runs i n = .live L
    · obtain ⟨i, n, y, v, L, rfl, l⟩ := l
      simp only [SeedEngine.Specified.Witness.taken, pe, show (dressed x t k).runs i n = _ from l, filling, List.foldlM_nil, pure_bind] at s
      simp only [pe] at hP
      exact hr' i n y (Z.fill₀ L.req.prog i (L.view.len + 1) L.sent y) v _ (fixed_leaves _ (hP (.reply i n (Z.fill₀ L.req.prog i (L.view.len + 1) L.sent y) v)) _ s)
    · rw [pe, (taking_plain l).2] at s
      simp only [pe] at hP
      exact fixed_leaves _ (hP _) _ s
  · rw [pe] at h
    have going {i n L} (r : x.runs i n = .joining L ∨ x.runs i n = .live L) : L.req.prog = Q :=
      let ⟨_, _, _, p⟩ := hx.1.runs i n L r; one _ _ p
    cases c <;> simp only [Call.program] at h
    case start => obtain ⟨y, p, rfl⟩ := Option.map_eq_some_iff.1 h; exact one _ _ p
    case peek =>
      obtain ⟨y, p, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨-, -, _, _, a, b⟩ := hx.1.joined _ _ y p
      exact b ▸ one _ _ a
    case join | reply | verdict =>
      split at h
      · exact (Option.some.inj h).symm.trans (going (.inl ‹_›))
      · exact (Option.some.inj h).symm.trans (going (.inr ‹_›))
      · cases h
    all_goals cases h

theorem Obeys.later (F : Obeys e see J) {c s r} (hs : J s) (f : Fresh (see s)) (hr : r ∈ (e c s).support) :
    Later (see s) (see r.2) ∧ ∀ j n rid o, (see r.2).runs j n = .passed rid o →
      (see s).runs j n = .passed rid o ∨ (∃ v, c = .verdict j n v) ∧ Tagged rid o := by
  obtain ⟨-, k⟩ | k := F c s hs r hr
  · rw [k]; exact ⟨.same f rfl rfl rfl, fun _ _ _ _ h => .inl h⟩
  · exact k (fun c y => Later (see s) y.2 ∧ ∀ j n rid o, y.2.runs j n = .passed rid o →
      (see s).runs j n = .passed rid o ∨ (∃ v, c = .verdict j n v) ∧ Tagged rid o) (engine_later f)
      fun _ _ _ _ _ _ h => ⟨h.1, fun j n rid o q => (h.2 j n rid o q).imp_right fun ⟨⟨_, w⟩, _⟩ => nomatch w⟩
theorem Obeys.count (F : Obeys e see J) {c s r} (hs : J s) (hr : r ∈ (e c s).support) (n : ∀ j, c ≠ .draw j) :
    (see r.2).count = (see s).count := by
  obtain ⟨-, k⟩ | k := F c s hs r hr
  · rw [k]
  · refine k (fun c y => (∀ j, c ≠ .draw j) → y.2.count = (see s).count) (fun c => ?_) (fun _ _ _ _ _ _ h _ => h nofun) n
    by_cases d : ∀ j, c ≠ .draw j
    · exact Joined.Proof.Guess.leaves_mono (counts_kept c d) fun _ h _ => h
    · exact Joined.Proof.Guess.leaves_all (fun _ h => absurd h d) _
theorem Obeys.named (F : Obeys e see J) {j x u s r} (hs : J s) (hr : r ∈ (e (.start j x u) s).support) :
    ∀ b ∈ r.1, Named b.1 ((see r.2).runs j ((see s).count j)) := by
  obtain ⟨⟨_, k⟩, -⟩ | k := F _ s hs r hr
  · cases k
  · refine k (fun c => match c with
      | .start j .. => fun y => ∀ b ∈ y.1, Named b.1 (y.2.runs j ((see s).count j))
      | _ => fun _ => True) (fun c => ?_) fun _ _ _ _ _ _ h => h
    cases c
    case start i x u =>
      simp only [engine]
      split
      · exact leaves_pure nofun
      · split
        exacts [leaves_any fun _ => leaves_pure fun b hb => by cases hb; dsimp only; rw [put_same]; rfl, leaves_pure nofun]
    all_goals exact Joined.Proof.Guess.leaves_all (fun _ => trivial) _

theorem kept_step (L : Like e see J) (F : Obeys e see J) (C : Finset G.H) (x : S.Calls) (u : (S.Memory × Unit) × σ)
    (h : J u.2 ∧ Kept u.1.1 (see u.2)) : ∀ r ∈ (under e (host call C idle) x u).support, J r.2.2 ∧ Kept r.2.1.1 (see r.2.2) := by
  obtain ⟨⟨m, w⟩, s⟩ := u
  obtain ⟨hs, h⟩ := h
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  clear hr
  have one {c : S.E.Call} {s y} (hs : J s) (h : Kept m (see s)) (hy : y ∈ (lawWith e (call c) s).support) (n : ∀ j, c ≠ .draw j) :
      J y.2 ∧ Kept m (see y.2) := by
    rw [lawWith_call] at hy
    exact ⟨L.keep _ _ hs _ hy, h.later (F.later hs h.fresh hy).1 (F.count hs hy n)⟩
  rcases x with c | ask
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    exact one hs h hy nofun
  cases ask with
  | fix t => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz; exact one hs h hy nofun
  | draw i =>
    obtain ⟨⟨a, s'⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [lawWith_call] at hy
    have l := (F.later hs h.fresh hy).1
    have j' := L.keep _ _ hs _ hy
    obtain ⟨rfl, same⟩ | ⟨ne, count, -⟩ := L.moves _ s hs _ hy
    · exact ⟨j', h.later l same.1⟩
    · obtain ⟨g, rfl⟩ := Option.ne_none_iff_exists'.1 ne
      refine ⟨j', l.fresh, fun j => ?_, fun j y hy => l.named _ _ _ (h.names j y hy), fun j kid pts e =>
        let ⟨n, o, a, b⟩ := h.keys j kid pts e; ⟨n, o, l.passed _ _ _ _ a, b⟩⟩
      rw [show (see s').count = _ from count]
      by_cases e : j = i
      · subst e; simp only [update_self]; exact congrArg (· + 1) (h.salts j)
      · simpa only [update_of_ne e, update_of_ne (S.holder.injective.ne e)] using h.salts j
  | start i x =>
    obtain ⟨⟨a, s'⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
    obtain ⟨j', k⟩ := one hs h hy nofun
    rw [lawWith_call] at hy
    have named := F.named hs hy
    rcases a with _ | ⟨rid, macs⟩
    · exact ⟨j', k⟩
    · refine ⟨j', k.fresh, k.salts, fun j y hy => ?_, k.keys⟩
      by_cases e : j = i
      · subst e
        simp only [update_self, List.mem_append, List.mem_singleton] at hy
        obtain hy | rfl := hy
        exacts [k.names _ _ hy, h.salts j ▸ named _ rfl]
      · exact k.names j y (by simpa only [update_of_ne e] using hy)
  | join i n y =>
    simp only [host] at hz
    split at hz
    · obtain ⟨⟨a, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
      obtain ⟨j', k⟩ := one hs h hy nofun
      cases a <;> first | exact ⟨j', k.shut _ _⟩ | exact ⟨j', k⟩
    · obtain rfl := mem_lawWith_pure.1 hz; exact ⟨hs, h⟩
  | round i n y =>
    simp only [host] at hz
    split at hz
    · obtain ⟨⟨a, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
      obtain ⟨j', k⟩ := one hs h hy nofun
      cases a <;> first | exact ⟨j', k.shut _ _⟩ | exact ⟨j', k⟩
    · obtain rfl := mem_lawWith_pure.1 hz; exact ⟨hs, h⟩
  | verdict i n y =>
    simp only [host] at hz
    split at hz
    · rename_i run rid e'
      obtain ⟨v, hv, hz⟩ := mem_lawWith_seq.1 hz
      obtain ⟨⟨a, s'⟩, hv', hz⟩ := mem_lawWith_seq.1 hz
      obtain ⟨j', k⟩ := one hs h hv nofun
      rw [lawWith_call] at hv'
      obtain rfl : s' = v.2 := L.result _ _ _ j' _ hv'
      obtain rfl : a = ((see v.2).runs (S.holder i) run).result := (L.moves (.result (S.holder i) run) _ j' _ hv').1
      have named := k.names i _ (List.mem_of_getElem? e')
      cases c : (see v.2).runs (S.holder i) run <;> simp only [c, Run.result] at hz named <;> obtain rfl := mem_lawWith_pure.1 hz
      any_goals exact ⟨j', k.shut _ _⟩
      refine ⟨j', k.fresh, k.salts, (k.shut i n).names, fun j kid pts e' => ?_⟩
      by_cases d : j = i
      · subst d
        simp only [update_self, update_apply] at e'
        split_ifs at e' with q
        · subst q; cases e'; exact ⟨run, _, c.trans (by rw [show _ = rid from named]), rfl, rfl⟩
        · exact k.keys _ _ _ e'
      · exact k.keys j kid pts (by simpa only [update_of_ne d] using e')
    · obtain rfl := mem_lawWith_pure.1 hz; exact ⟨hs, h⟩
  | under kid x =>
    simp only [host] at hz
    split at hz
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
      have : y.2 = s := by
        rcases x with (_ | _) | _
        · obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
          exact (mem_lawWith_sample.1 hy').2
        · obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
          exact (mem_lawWith_sample.1 hy').2
        · rw [mem_lawWith_pure.1 hy]
      exact this ▸ ⟨hs, h⟩
    · obtain rfl := mem_lawWith_pure.1 hz; exact ⟨hs, h⟩
theorem kept_path (L : Like e see J) (F : Obeys e see J) (C : Finset G.H) {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) {μ m s}
    (hs : J s) (h : Kept m (see s)) : ∀ r ∈ (lawWith e (q.serve (copied C) (μ, m)) s).support, Kept r.1.2.2 (see r.2) := by
  intro r hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  refine (lawWith_inv (Inv := fun u : (Joined.Witness.Keygen.Mirror S × S.Memory) × σ => J u.2 ∧ Kept u.1.2 (see u.2))
    (fun c u i z hz => ?_) q ⟨hs, h⟩ y hy).2
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  obtain ⟨v', hv', rfl⟩ := mem_lawWith_map.1 hv
  rw [lawWith_serve, PMF.mem_support_map_iff] at hv'
  obtain ⟨w, hw, rfl⟩ := hv'
  exact lawWith_inv (Inv := fun u : (S.Memory × Unit) × σ => J u.2 ∧ Kept u.1.1 (see u.2)) (kept_step L F C) _ i w hw

/-- Verdict on a run other than the first. -/
def later : S.E.Call → Bool
  | .verdict _ n _ => n ≠ 1
  | _ => false
theorem one_path (L : Like e see J) (F : Obeys e see J) {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) (hq : q.Calls later 0) {s}
    (hs : J s) (h : One (see s)) : ∀ r ∈ (lawWith e q s).support, One (see r.2) := by
  induction q generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hq b) hs h r hr
  | ask c f ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have l := F.later hs h.1 hz
    refine ih z.1 ((hq.2 z.1).mono (Nat.sub_le ..)) (L.keep _ _ hs _ hz) ⟨l.1.fresh, fun j n rid o e => ?_⟩ r hr
    obtain k | ⟨⟨v, rfl⟩, t⟩ := l.2 j n rid o e
    exacts [h.2 _ _ _ _ k, ⟨by simpa [later] using hq.1, t⟩]
theorem until_first {p : S.E.Plan} {wrap} (none₁ : ∀ s l, p.lasting s l = none) : (untilVerdict S.X p wrap).Calls later 0 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog S.E.Call (Call.Ans S.E) γ} (h : ∀ i, (f i).Calls later 0) :
      (inTurn f).Calls later 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ i, (f i).Calls later 0) : (p.ask z f).Calls later 0 := turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog S.E.Hash (Hash.Ans S.E) γ) : (SeedEngine.Setting.hashing q).Calls later 0 :=
    via_none (k := fun z => call (R := Call.Ans S.E) (Call.hash z)) (fun z => .call_zero rfl _) q
  have sends {ν v f y} (h : ∀ i, (f i).Calls later 0) : (p.sends S.X ν v f y).Calls later 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have round (ν n v s a) : (rounds S.X p wrap ν n v s a).Calls later 0 := by
    induction n generalizing v s a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero rfl _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog S.E.Call (Call.Ans S.E) α} {f : α → Prog S.E.Call (Call.Ans S.E) β} (h : q.Calls later 0)
      (k : ∀ x, (f x).Calls later 0) : (q >>= f).Calls later 0 := h.bind k
  have one (c : S.E.Call) (h : later c = false) : (call (R := Call.Ans S.E) c).Calls later 0 := .call_zero h _
  refine seq (seq (turn fun l => by rw [none₁]; trivial) fun _ => seq (ask fun j => one (.draw j) rfl) fun d =>
    seq (one _ rfl) fun rid => .map (ask fun j => one (.start j _ _) rfl)) fun x => ?_
  refine seq (sends fun j => one (.join j _ _ _) rfl) fun s => seq (round ..) fun y => ?_
  split
  · trivial
  · exact .map (ask fun j => one (.verdict j _ _) rfl)
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
