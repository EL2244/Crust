import Sylvanite.Witness.Pays
/-! The forger with one key, built from an attacker that pays for its last queries, never forges. -/
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme
open Sylvanite.Comp hiding pure
variable {Q α : Type} {R : Q → Type} {M : Model Q R} {Leak : Type}
  (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim) (E : S.Echo X)

private theorem any {Q R α} (c : Comp Q R α) : Always (fun _ => True) c :=
  Always.of_forall (fun _ => trivial) c

private theorem mono {Q R α} {P P' : α → Prop} {c : Comp Q R α} (h : Always P c)
    (e : ∀ a, P a → P' a) : Always P' c := by
  induction c with
  | pure a => exact e a h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b m => ih b (h b m)

private theorem lift {G RG} {P : α → Prop} {c : Comp Q R α} (h : Always P c) :
    Always P (alone (hon c) : M.Adv G RG α) := (h.subst _).subst _

theorem rand_used (p f) : ∀ o ∈ (S.rand p f).support, o.2.used = f.used := by
  intro o h
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl

theorem rands_used (i t xs f) : ∀ o ∈ (S.rands i t xs f).support, o.2.used = f.used := by
  induction xs generalizing f with
  | nil => intro o h; cases (PMF.mem_support_pure_iff ..).1 h; rfl
  | cons x xs ih =>
    intro o h
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact (ih _ b hb).trans (rand_used S _ _ a ha)

/-- What a call leaves unchanged. -/
def Kept (s s' : S.Forging X) : Prop :=
  s'.forgery = s.forgery ∧ s'.fn.used = s.fn.used ∧
    ((s.live.getD 0 none).isSome → (s'.live.getD 0 none).isSome)

theorem Kept.rfl {s} : Kept S X s s := ⟨.refl _, .refl _, id⟩

theorem forgeRequest_kept (i t lens k s) :
    Always (fun o => Kept S X s o.2) (S.forgeRequest X E i t lens k s) := by
  refine (any _).bind fun ⟨_, ck⟩ _ => ?_
  cases ck; · exact .rfl S X
  refine (any _).bind fun ⟨_, o⟩ _ => ?_
  rcases o with _ | ⟨req, st⟩; · exact .rfl S X
  exact (any _).bind fun _ _ => .rfl S X

theorem onLive_always {β} {P : β × S.Forging X → Prop} {s : S.Forging X} {i d}
    {c : Bytes × Bytes → Forger M Leak (β × S.Forging X)} (h : P (d, s))
    (h' : ∀ k, s.live.getD i none = some k → Always P (c k)) : Always P (S.onLive X s i d c) := by
  unfold onLive
  cases e : s.live.getD i none
  exacts [h, h' _ e]

def Answered : ∀ q : Srv, q.Ans Leak → Prop
  | .eval i .., r => i = 0 ∧ r.2.isSome
  | _, _ => False

theorem forgeCall_kept (made q s) :
    Always (fun o => Kept S X s o.2 ∧ (Answered q o.1 → (s.live.getD 0 none).isSome))
      (S.forgeCall (M := M) L X E made q s) := by
  have r := Kept.rfl S X (s := s)
  cases q with
  | key src =>
    refine ⟨⟨rfl, rfl, fun h => ?_⟩, nofun⟩
    rcases e : s.live with _ | ⟨a, l⟩ <;> simp_all
  | corrupt i => exact onLive_always S X ⟨r, nofun⟩ fun _ _ => (any _).map fun _ _ => ⟨r, nofun⟩
  | upkeep i => exact onLive_always S X ⟨r, nofun⟩ fun _ _ => (any _).map fun _ _ => ⟨r, nofun⟩
  | eval i t req =>
    refine onLive_always S X ⟨r, fun h => nomatch h.2⟩ fun k e => ?_
    have : i = 0 → (s.live.getD 0 none).isSome := fun h => by subst h; rw [e]; rfl
    split <;> exact (any _).map fun _ _ => ⟨r, fun h => this h.1⟩
  | value i t x =>
    refine onLive_always S X ⟨r, nofun⟩ fun _ _ => lift ((any _).bind fun ⟨_, b⟩ _ => ?_)
    cases b; · exact ⟨r, nofun⟩
    exact (Always.coin (rand_used S _ _)).map fun _ h => ⟨⟨rfl, h, id⟩, nofun⟩
  | check i t x y =>
    refine (lift (Always.coin (rand_used S _ _))).bind fun o h => ?_
    exact onLive_always S X ⟨⟨rfl, h, id⟩, nofun⟩ fun _ _ => lift ((any _).bind fun _ _ =>
      (any _).map fun _ _ => ⟨⟨rfl, h, id⟩, nofun⟩)
  | session i t xs shown =>
    refine onLive_always S X ⟨r, nofun⟩ fun _ _ => lift
      ((forgeRequest_kept S X E ..).bind fun ⟨⟨_, o⟩, s'⟩ h => ?_)
    rcases o with _ | ⟨req, st, resp⟩; · exact ⟨h, nofun⟩
    refine (any _).bind fun ⟨_, o⟩ _ => ?_
    cases o; · exact ⟨h, nofun⟩
    refine (any _).bind fun ⟨⟨_, d⟩, _⟩ _ => ?_
    dsimp only
    split_ifs; · exact ⟨h, nofun⟩
    exact (Always.coin (rands_used S _ _ _ _)).map fun _ e => ⟨⟨h.1, e.trans h.2.1, h.2.2⟩, nofun⟩
  | start i t xs =>
    exact (onLive_always S X (P := fun o => Kept S X s o.2) r fun _ _ =>
      lift (forgeRequest_kept S X E ..)).map fun _ h => ⟨h, nofun⟩
  | finish j resp =>
    simp only [forgeCall]
    split
    exacts [(any _).map fun _ _ => ⟨r, nofun⟩, ⟨r, nofun⟩]

theorem cnt_note {b : Book} {q r t} (h : 0 < (S.note b q r).cnt 0 t) :
    0 < b.cnt 0 t ∨ Answered q r := by
  cases q <;> simp only [note, Book.answer] at h <;> (repeat' split at h) <;>
    simp_all [Answered]
  split at h <;> simp_all

/-- No forgery, the ghost's book, no more points paid for than last queries made, and a live key
once a request has been answered. -/
def Clean (s : S.Forging X) (g : Spent) : Prop :=
  s.forgery = none ∧ s.book = g.1 ∧
    (∀ t, (s.fn.used.countP fun u => (u.1, u.2.1) = (0, t)) ≤ g.2 t) ∧
    ∀ t, 0 < g.1.cnt 0 t → (s.live.getD 0 none).isSome

theorem forgeHash_clean {made : List (Named Leak)} (hm : made.length = 1) (q s) (g : Spent)
    (hp : ∀ p ∈ L.parse q, g.2 p.2.1 < g.1.cnt 0 p.2.1 * S.nOut) (h : Clean S X s g) :
    Always (fun o => Clean S X o.2 (g.1, spend L.parse q g.2))
      (S.forgeHash (M := M) L X made q s) := by
  have h' : Clean S X s (g.1, spend L.parse q g.2) :=
    ⟨h.1, h.2.1, fun t => (h.2.2.1 t).trans (Nat.le_add_right ..), h.2.2.2⟩
  refine (any _).bind fun r _ => ?_
  split; swap; · exact h'
  rename_i nm t x e
  split; swap; · exact h'
  rename_i i ei
  obtain rfl : i = 0 := by
    have := (List.idxOf?_eq_some_iff.1 ei).1
    simp at this; omega
  refine (any _).bind fun ⟨_, b⟩ _ => ?_
  cases b; · exact h'
  have lt := hp _ e
  have live := h.2.2.2 t (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt))
  simp only [Bool.not_true, Bool.false_eq_true, if_false, live, if_true]
  refine Always.bind (P := fun o => o.1.isSome ∧ ∀ t', (o.2.used.countP fun u =>
    (u.1, u.2.1) = (0, t')) ≤ spend L.parse q g.2 t') (lift ?_) fun ⟨y, f⟩ ⟨a, c⟩ => ?_
  · unfold limited
    split_ifs with c₁ c₂
    · exact (Always.coin (rand_used S _ _)).map fun o e => ⟨rfl, fun t' => e ▸ h'.2.2.1 t'⟩
    · refine (Always.coin (rand_used S _ _)).map fun o e' => ⟨rfl, fun t' => ?_⟩
      have := h.2.2.1 t'
      simp only [Prod.map_snd, id, e', List.countP_cons, spend, e] at this ⊢
      by_cases t = t' <;> simp_all
    · exact absurd ((h.2.2.1 t).trans_lt (h.2.1 ▸ lt)) c₂
  · cases y; · cases a
    exact ⟨h.1, h.2.1, c, h.2.2.2⟩

theorem makeKeys_length (u) :
    Always (·.length = u) (S.makeKeys (M := M) L u) := by
  induction u with
  | zero => exact rfl
  | succ u ih => exact ih.bind fun ks h => (any _).bind fun _ _ => (any _).map fun _ _ => by simp [h]

theorem Pays.forger {ok} {A : M.Adv Srv (Srv.Ans Leak) α}
    (h : Pays S.nOut L.parse ok (fun _ => True) (noteB S) A) :
    Always (·.2.2 = []) (S.forger L X E 1 A) := by
  refine (makeKeys_length S L 1).bind fun made hm => Always.map
    (P := fun o => o.2.forgery = none) ?_ fun o e => by rw [e]; rfl
  refine Tr.always (pre := fun _ _ => True) (step := fun _ _ _ _ => True) (g := ())
    (fun _ _ _ => ⟨(), trivial⟩) ((Tr.sim (I := fun s g _ => Clean S X s g) ?_ h
      ⟨rfl, rfl, fun _ => le_rfl, fun _ => nofun⟩).mono fun _ _ ⟨_, _, c⟩ => c.1)
  rintro ((x | q) | q) s g _ hp c <;> refine Tr.of_always ?_ _
  · exact (any _).map fun _ _ => ⟨g, rfl, c⟩
  · simp only [forgeStep, c.1, Option.isSome_none, Bool.false_eq_true, if_false]
    exact mono (forgeHash_clean S L X hm q s g hp.2 c) fun o e => ⟨_, rfl, e⟩
  · simp only [forgeStep, c.1, Option.isSome_none, Bool.false_eq_true, if_false]
    refine (forgeCall_kept S L X E made q s).map fun o ⟨k, a⟩ =>
      ⟨(S.note g.1 q o.1, g.2), ⟨rfl, rfl⟩, k.1.trans c.1, by rw [← c.2.1], fun t => ?_, fun t p => ?_⟩
    · exact k.2.1 ▸ c.2.2.1 t
    · exact k.2.2 ((cnt_note S p).elim (c.2.2.2 t) a)

end Sylvanite.Witness
