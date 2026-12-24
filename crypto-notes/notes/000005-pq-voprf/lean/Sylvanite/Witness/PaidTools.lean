import Sylvanite.Witness.Fields
import Sylvanite.Witness.Live
import Sylvanite.Witness.Password
import Sylvanite.Witness.OmuProber
/-! The attackers of the server-side witnesses pay for their last queries, or miss the length. -/
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R}
  (parse : Q → Option (Bytes × Bytes × Bytes))

/-- One for a last query. -/
def lastW (q : Q) : ℕ := if (parse q).isSome then 1 else 0
/-- One for a last query under a tag other than `t`. -/
def otherW (t : Bytes) (q : Q) : ℕ :=
  if (parse q).isSome ∧ (parse q).map (·.2.1) ≠ some t then 1 else 0

theorem otherW_le (t q) : otherW parse t q ≤ lastW parse q := by
  unfold otherW lastW; split_ifs with a b <;> simp_all

variable {parse} {S : Scheme Q R Leak}

/-- A hashing program with at most `k` last queries, all under `t`, and `k` credits left. -/
theorem paid_alone_spend {c : Comp Q R α} {p : α → Prop} {t k} {g : Spent}
    (h : c.Cost (lastW parse) k) (h' : c.Cost (otherW parse t) 0) (hp : Always p c)
    (hg : k = 0 ∨ g.2 t + k ≤ g.1.cnt 0 t * S.nOut) :
    Tr (paidPre (M := M) S parse) (paidStep S parse)
      (fun a g' => p a ∧ g'.1 = g.1 ∧ g'.2 t ≤ g.2 t + k) (alone (hon c)) g := by
  induction c generalizing k g with
  | pure a => exact ⟨hp, rfl, by omega⟩
  | sample d f ih => exact fun b m => ih b (h.of_sample b) (h'.of_sample b) (hp b m) hg
  | query q f ih =>
    obtain ⟨a1, a2⟩ := h.of_query
    obtain ⟨b1, b2⟩ := h'.of_query
    cases e : parse q with
    | none =>
      refine ⟨by simp [paidPre, e], fun r g' s => ?_⟩
      obtain rfl : g' = g := by simpa [paidStep, e] using s
      exact ih r ((a2 r).mono (by omega)) ((b2 r).mono (by omega)) (hp r) hg
    | some x =>
      have ht : x.2.1 = t := by by_contra c; simp [otherW, e, c] at b1
      have h1 : lastW parse q = 1 := by simp [lastW, e]
      refine ⟨by simp only [paidPre, e, Option.mem_def, Option.some.injEq]; rintro _ rfl; rw [ht]; omega,
        fun r g' s => ?_⟩
      obtain rfl : g' = _ := s
      refine (ih r (a2 r) ((b2 r).mono (by omega)) (hp r) (.inr ?_)).mono fun a g' o => ⟨o.1, o.2.1, ?_⟩
      · simp [e, ht]; omega
      · have := o.2.2; simp [e, ht] at this; omega

theorem paid_alone_quiet {c : Comp Q R α} {p : α → Prop} {g : Spent}
    (h : c.Cost (lastW parse) 0) (hp : Always p c) :
    Tr (paidPre (M := M) S parse) (paidStep S parse) (fun a g' => p a ∧ g' = g) (alone (hon c)) g := by
  induction c with
  | pure a => exact ⟨hp, rfl⟩
  | sample d f ih => exact fun b m => ih b (h.of_sample b) (hp b m)
  | query q f ih =>
    obtain ⟨a1, a2⟩ := h.of_query
    have e : parse q = none := by
      cases e : parse q; · rfl
      simp [lastW, e] at a1
    refine ⟨by simp [paidPre, e], fun r g' s => ?_⟩
    obtain rfl : g' = g := by simpa [paidStep, e] using s
    exact ih r ((a2 r).mono (by omega)) (hp r)

theorem paid_call (q : Srv) (g : Spent) : Tr (paidPre (M := M) S parse) (paidStep S parse)
    (fun r g' => g' = (S.note g.1 q r, g.2)) (call (RG := Srv.Ans Leak) q) g :=
  Tr.ask trivial fun _ _ e => e

theorem any_always {Q R α} (c : Comp Q R α) : Always (fun _ => True) c :=
  .of_forall (fun _ => trivial) c

theorem paid_pure (a : α) : Paid (M := M) S parse (pure a) := trivial

/-- The one-more game around an attacker, for any scheme `S'`, only adds tests. -/
theorem Paid.omu {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Paid S parse A) (S' : Scheme Q R Leak) :
    Paid S parse (S'.omu A) := by
  refine Tr.bind (Tr.sim (I := fun _ g g₁ => g = g₁) ?_ h rfl) fun ⟨f, b⟩ g hg => ?_
  · rintro (q | q) s g _ hq rfl
    · exact Tr.map (P := fun r g' => paidStep S parse (.inl q) r g g') (Tr.ask hq fun _ _ e => e)
        fun _ g' e => ⟨g', e, rfl⟩
    · exact (paid_call q g).map fun _ g' e => ⟨g', e, rfl⟩
  clear hg
  dsimp only
  split_ifs; swap; · trivial
  induction f.2.2 generalizing g with
  | nil => trivial
  | cons io l ih =>
    exact ((paid_call _ g).map (P₂ := fun _ _ => True) fun _ _ _ => trivial).bind fun _ g' _ =>
      (ih g').bind fun _ _ _ => trivial

theorem Paid.predict {c : M.Adv Srv (Srv.Ans Leak) (Option Bytes)} (h : Paid S parse c) (p) :
    Paid S parse (predict c p) :=
  Tr.bind h fun _ g _ => (paid_call _ g).bind fun _ _ _ => trivial

variable (parse) in
/-- The client's programs under the tag `t`: only Finalize makes last queries, at most `n`, under `t`. -/
structure Tidy (S : Scheme Q R Leak) (t : Bytes) (n : ℕ) where
  Under : S.St → Prop
  validate : ∀ pk r, (S.validate pk r).Cost (lastW parse) 0
  blind : ∀ ck xs, (S.blind ck t xs).Cost (lastW parse) 0
  state : ∀ ck xs, Always (fun o => ∀ a ∈ o.2, Under a.2) (S.blind ck t xs)
  finalize : ∀ st r, (S.finalize st r).Cost (lastW parse) n
  tagged : ∀ st r, Under st → (S.finalize st r).Cost (otherW parse t) 0

variable {S' : Scheme Q R Leak} {t : Bytes} (Y : Tidy parse S' t S.nOut)

theorem first_credit {l o req l'} {resp : Bytes} :
    (S.note (S.note {} (.key none) (l, o)) (.eval 0 t req) (l', some resp)).cnt 0 t = 1 := by
  simp [note, Book.answer]

include Y

theorem paid_client (t' xs k) : Paid S parse (Omu.client S' M t t' [xs] k) := by
  refine (paid_call _ _).bind ?_
  rintro ⟨l, _ | ⟨pk, ref⟩⟩ _ rfl; · trivial
  refine (paid_alone_quiet (Y.validate ..) (any_always _)).bind ?_
  rintro ⟨_, _ | ck⟩ _ ⟨-, rfl⟩; · trivial
  refine Tr.bind (P := fun _ _ => True) ?_ fun _ _ _ => trivial
  refine (paid_alone_quiet (Y.blind ..) (Y.state ..)).bind ?_
  rintro ⟨_, _ | ⟨req, st⟩⟩ _ ⟨hs, rfl⟩; · trivial
  refine (paid_call _ _).bind ?_
  rintro ⟨_, _ | resp⟩ _ rfl; · trivial
  refine (paid_alone_spend (Y.finalize ..) (Y.tagged _ _ (hs _ rfl)) (any_always _)
    (.inr (by simp [first_credit]))).bind ?_
  rintro ⟨⟨_, _ | ys⟩, _⟩ _ -; · trivial
  dsimp only; split_ifs <;> trivial

theorem paid_viaTag (xs) :
    Paid S parse (viaTag (M := M) (Leak := Leak) t (clientStart S' t xs) (clientFin S')) := by
  refine (paid_call _ _).bind ?_
  rintro ⟨l, _ | ⟨pk, ref⟩⟩ _ rfl; · trivial
  refine (paid_alone_quiet (p := fun o => ∀ a ∈ o, Y.Under a.2) ?_ ?_).bind ?_
  · refine .bind' (m := 0) (Y.validate ..) (fun ⟨_, o⟩ => ?_) le_rfl
    cases o; exacts [.pure _ _, (Y.blind ..).map _]
  · refine (any_always _).bind fun ⟨_, o⟩ _ => ?_
    cases o; exacts [nofun, (Y.state ..).map fun _ => id]
  rintro (_ | ⟨req, st⟩) _ ⟨hs, rfl⟩; · trivial
  refine (paid_call _ _).bind ?_
  rintro ⟨_, _ | resp⟩ _ rfl; · trivial
  exact (paid_alone_spend ((Y.finalize ..).map _) ((Y.tagged _ _ (hs _ rfl)).map _) (any_always _)
    (.inr (by simp [first_credit]))).mono fun _ _ _ => trivial

/-- One query after the other. -/
def askEach : List Q → Comp Q R Unit
  | [] => pure ()
  | q :: qs => Comp.ask q >>= fun _ => askEach qs

omit Y in
theorem askEach_cost (w : Q → ℕ) (qs : List Q) : (askEach (R := R) qs).Cost w (qs.map w).sum := by
  induction qs with
  | nil => exact .pure _ _
  | cons q qs ih => exact .bind (Cost.ask _) fun _ => ih

omit Y

theorem stuck_cost {w : Q → ℕ} {c : Comp Q R α} {n} (h : c.Cost w n) : (stuck c).Cost w n := by
  induction h with
  | pure a n => exact .pure _ _
  | query q k n _ ih => exact .query _ _ _ ih
  | sample p k n _ ih => exact ih _

/-- `watcher` makes no last query, and calls only `key`, `enrol` and `watch`. -/
theorem watcher_quiet (hv : ∀ pk r, (S.validate pk r).Cost (lastW parse) 0)
    (hb : ∀ ck xs, (S.blind ck t xs).Cost (lastW parse) 0) {w : (M.E ⊕ Q) ⊕ Pw → ℕ}
    (h1 : ∀ q, w (.inl (.inr q)) ≤ lastW parse q) (h2 : w (.inr (.srv (.key none))) = 0)
    (h3 : ∀ D, w (.inr (.enrol D)) = 0) (h4 : w (.inr (.watch 0 t)) = 0) (D l) :
    (watcher (M := M) S D t l).Cost w 0 := by
  refine .bind' (m := 0) (Cost.ask _) (fun ⟨_, o⟩ => ?_) h2.le
  cases o; · exact .pure _ _
  refine .bind' (m := 0) (Cost.ask _) (fun _ => .bind' (m := 0) (Cost.ask _) (fun _ => Cost.map ?_ _)
    h4.le) (h3 _).le
  refine Cost.subst (w := fun q => w (.inl q)) (fun _ => Cost.ask _)
    (Cost.subst (w := lastW parse) (fun q => (Cost.ask (Sum.inr q)).mono (h1 q)) ?_)
  induction l with
  | nil => exact .pure _ _
  | cons x l ih =>
    refine .bind' (m := 0) (.bind' (m := 0) (hv ..) (fun ⟨_, o⟩ => ?_) le_rfl) (fun _ => ih.map _) le_rfl
    cases o; exacts [.pure _ _, (hb ..).map _]

/-! ### Missing the length -/

variable {ok : Bytes → Prop} {n : ℕ}

theorem misses_alone {c : M.Prog α} {p : α → Prop} (hp : Always p c) (g) :
    Tr (fun _ _ => True) (countStep (M := M) (Leak := Leak) ok) (fun a g' => p a ∧ g' = g) (alone c) g := by
  induction c with
  | pure a => exact ⟨hp, rfl⟩
  | sample d f ih => exact fun b m => ih b (hp b m)
  | query q f ih => exact ⟨trivial, fun r g' s => (show g' = g from s) ▸ ih r (hp r)⟩

theorem misses_key (g) : Tr (fun _ _ => True) (countStep (M := M) (Leak := Leak) ok)
    (fun _ g' => g' = g) (call (RG := Srv.Ans Leak) (.key none)) g := ⟨trivial, fun _ _ e => e⟩

theorem misses_pure (i t) : Misses (M := M) (Leak := Leak) ok n (pure (i, t, [])) := by
  simp [Misses, Tr, pure_def]

/-- A client that claims at most `n` pairs under the tag of its one request. -/
theorem misses_client {k} (hk : k ≤ n) (xs) : Misses ok n (Omu.client S M t t [xs] k) := by
  have nil : ∀ g : Bytes → ℕ, ([] : Omu.Pairs).length ≠ g t * n + 1 := fun g => by simp
  refine (misses_key _).bind ?_
  rintro ⟨l, _ | ⟨pk, ref⟩⟩ _ rfl; · exact nil _
  refine (misses_alone (any_always _) _).bind ?_
  rintro ⟨_, _ | ck⟩ _ ⟨-, rfl⟩; · exact nil _
  refine Tr.bind (P := fun ps g => ps = none ∨ 0 < g t) ?_ fun ps g h => ?_
  · refine (misses_alone (any_always _) _).bind ?_
    rintro ⟨_, _ | ⟨req, st⟩⟩ _ ⟨-, rfl⟩; · exact .inl rfl
    refine Tr.bind (P := fun r g => r.2.isSome → 0 < g t) ⟨trivial, fun r g e h => ?_⟩ ?_
    · simp only [countStep, h, and_self, if_true] at e; exact e.2.2
    rintro ⟨_, _ | resp⟩ g h; · exact .inl rfl
    refine (misses_alone (any_always _) _).bind ?_
    rintro ⟨⟨_, _ | ys⟩, _⟩ _ ⟨-, rfl⟩; · exact .inl rfl
    dsimp only; split_ifs
    exacts [.inr (h rfl), .inl rfl]
  · rcases h with rfl | h
    · simp [Tr, pure_def]
    · have : ((ps.getD []).take k).length ≤ k := List.length_take_le ..
      have := Nat.mul_le_mul_right n h
      show _ ≠ g t * n + 1
      dsimp only; omega

theorem each_length {Q R α β} (f : α → Comp Q R β) (xs : List α) :
    Always (·.length = xs.length) (Prober.each f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (any_always _).bind fun _ _ => ih.map fun _ e => congrArg (· + 1) e

/-- A prober whose requests are all ill formed, and that does not claim exactly one pair. -/
theorem misses_prober {rs F xs} (hr : ∀ r ∈ rs, ¬ ok r)
    (hx : (xs.take (Prober.need S t rs)).length ≠ 1) : Misses ok n (Prober.prober S M t rs F xs) := by
  refine (misses_key _).bind ?_
  rintro ⟨l, _ | ⟨pk, ref⟩⟩ _ rfl; · simp [Tr, pure_def]
  refine Tr.bind (P := fun _ g => g = 0) ?_ ?_
  · clear hx
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      refine Tr.bind (P := fun _ g => g = 0) (Tr.map (P := fun _ g => g = 0)
        ⟨trivial, fun a g e => ?_⟩ fun _ _ => id) ?_
      · simp only [countStep] at e
        split_ifs at e
        exacts [absurd e.1 (hr r (by simp)), e]
      · rintro _ _ rfl
        exact (ih fun r m => hr r (by simp [m])).map fun _ _ => id
  rintro as _ rfl
  refine (misses_alone ((each_length ..).subst _) _).bind ?_
  rintro ps _ ⟨e, rfl⟩
  simpa [Tr, pure_def, e] using hx

theorem need_ge {rs : List Bytes} (hr : rs ≠ []) (h0 : 0 < S.nOut) : 2 ≤ Prober.need S t rs := by
  have mono : ∀ (l : List Bytes) b, b.cnt 0 t ≤ (Prober.after S t l b).cnt 0 t := fun l => by
    induction l with
    | nil => exact fun _ => le_rfl
    | cons r l ih =>
      refine fun b => le_trans ?_ (ih _)
      dsimp only; unfold Book.answer; split_ifs <;> simp
  obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil hr
  have := mono l (Book.answer { keys := 1 } (0, t, S.reqId r))
  have e : (Book.answer { keys := 1 } (0, t, S.reqId r)).cnt 0 t = 1 := by simp [Book.answer]
  have := Nat.mul_le_mul (e ▸ this) h0
  exact Nat.succ_le_succ this

end Sylvanite.Witness
