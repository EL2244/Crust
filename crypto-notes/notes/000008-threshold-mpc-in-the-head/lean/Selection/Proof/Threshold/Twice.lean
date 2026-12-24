import Selection.Proof.Threshold.Honest
/-! Two runs of the rounds on one session, among other calls. -/
namespace Selection.Thr
open Faest Protocol Protocol.Sanity
open Faest.Prog hiding pure bind
variable {G : Protocol} {α σ : Type} {F : G.S.Functions} {f : Prf G} {K : Keys G} {pk : G.S.PK} {w : G.S.Key}
  {p p' : Plan G} {msg msg' : Bits} {sid : Sid G}

theorem sure_avoiding {h : Handler G.Api G.PrfSig σ} {I : σ → Prop} {bad : Call G → Bool}
    (hI : ∀ q s, bad q = false → I s → Sure F f K (fun r => I r.2) (h q s)) {a : Prog G.Api α} (ha : a.AtMost bad 0) {s : σ}
    (hs : I s) : Sure F f K (fun r => I r.2) (a.simulate h s) := by
  induction a generalizing s with
  | pure a => exact hs
  | unif n k ih => exact fun i => ih i (ha i) hs
  | query q k ih =>
    cases e : bad q with
    | true => simp [AtMost, e] at ha
    | false =>
      simp only [AtMost, e, Bool.false_eq_true, ite_false] at ha
      rw [simulate_query, sure_bind]; exact (hI q s e hs).mono fun r hr => ih r.1 (ha _) hr

/-- A call changes the entry of a session only if it starts the session. -/
theorem sure_entry (q : Call G) (s : State G) {x} (hs : s.sessions.lookup sid = x) (hq : x = none → starts G sid q = false) :
    Sure F f K (fun r => r.2.sessions.lookup sid = x) (G.oracles pk w q s) := by
  cases q with
  | fn q => exact hs
  | presign s' given =>
    simp only [oracles, bind_eq, pure_eq]
    split; · exact hs
    next new =>
    have ne : sid ≠ s' := fun e => by
      subst e
      cases x with
      | none => simp [starts] at hq
      | some => simp [hs] at new
    repeat with_reducible refine sure_bind.2 (sure_all fun _ => ?_)
    exact sure_pure.2 (by rw [lookup_cons, ite_eq_right ne, hs])
  | _ =>
    simp only [oracles, bind_eq, pure_eq]
    repeat' first
      | with_reducible exact sure_pure.2 hs
      | (with_reducible refine sure_bind.2 (sure_all fun _ => ?_))
      | split

theorem mean_twice (hG : G.Valid) (ht : 0 < G.t) (hp : p.Again p') {h : Handler G.Api G.PrfSig σ} {st : σ → State G}
    {into : σ → State G → σ}
    (h0 : ∀ s, h (.presign p.sid p.given) s = (G.oracles pk w (.presign p.sid p.given) (st s)).bind fun x => .pure (x.1, into s x.2))
    {before between s₀} {I₀ : σ → Prop} {I I' : G.S.Presig → Vector (Coins G) G.n → List G.Party → σ → Prop}
    (first : ∀ K, Sure F f K (fun r => I₀ r.2) (before.simulate h s₀)) (new : ∀ s, I₀ s → (st s).sessions.lookup p.sid = none)
    (start : ∀ pre coins s, I₀ s → I pre coins [] (into s { st s with sessions := (p.sid, pre, coins) :: (st s).sessions }))
    (S : ∀ pre coins, Serves F f pk p msg msg pre coins h (I pre coins))
    (mid : ∀ K b x pre coins s, I pre coins ((G.members p.Q).reverseAux []) s →
      Sure F f K (fun r => I' pre coins [] r.2) ((between b x).simulate h s))
    (S' : ∀ pre coins, Serves F f pk p' msg' msg' pre coins h (I' pre coins)) (U) :
    Mean F f (fun r => U r.1) (ex F (finTwice G pk w msg msg') U) ((twice G p p' msg msg' pk before between).simulate h s₀) := by
  obtain ⟨hp, hp', e, eg⟩ := hp
  simp only [twice, finTwice, bind_eq, pure_eq, simulate_bind, simulate_query, ex_bind, ex_mu F hG, ex_pure, h0, bind_assoc',
    pure_bind']
  refine Mean.sure fun K => (first K).mono fun r hr => mean_presign (fits_sid hp) _ (sure_Given _) (new _ hr)
    fun pre coins rs rx hc => ?_
  simp only [simulate_bind, simulate_pure]
  refine mean_rounds hG ht hp (S pre coins) hc (start pre coins _ hr) fun x s hs =>
    Mean.sure fun K => (mid K _ x pre coins s hs).mono fun r hr => ?_
  rw [← e]
  exact mean_rounds hG ht hp' (S' pre coins) (eg ▸ hc) hr fun _ _ _ _ => rfl

/-- The records of the session name the digest `Y`, and the listed honest holders have one. -/
def Named (sid : Sid G) (Y : G.Digest) (l : List G.Party) (records : G.Records) : Prop :=
  (∀ e ∈ records, e.1 = sid → e.2.2 = Y) ∧ ∀ i ∈ l, i ∉ G.corrupt → (sid, i, Y) ∈ records

variable {rule : Sid G → Duty G}

theorem serves_guarded (hG : G.Valid) (hp : p.Fits) (ha : Allowed (rule p.sid).rule p.sid p.Q) (pre coins) :
    Serves F f pk p msg msg pre coins (guarded rule pk w) fun l s =>
      s.2.sessions.lookup p.sid = some (pre, coins) ∧ Named p.sid (digestOf F pk msg) l s.1 := by
  have S := serves (F := F) (f := f) (pk := pk) (w := w) hG hp (rfl : _ = digestOf F pk msg) pre coins
    (V := fun _ _ => True) fun _ _ _ _ => trivial
  refine ⟨fun _ _ => rfl, fun i hi l s hs => ⟨hs.1, hs.2.1, List.forall_mem_cons.2 ⟨fun h => absurd hi h, hs.2.2⟩⟩,
    fun K i hi e l s hs => ?_, fun K i hi e l s hs => ?_⟩
  · rw [comp_round1 hG, ite_eq_left (approves_iff.2 ⟨ha, fun e he h _ => hs.2.1 e he h⟩)]
    refine (S.round1 K i hi e l _ ⟨hs.1, trivial⟩).mono fun r hr => ⟨⟨hr.1.1, ?_⟩, hr.2⟩
    show Named _ _ _ (if _ then _ else _)
    rw [ite_eq_left (by rw [hr.2]; exact Bool.or_true _)]
    exact ⟨List.forall_mem_cons.2 ⟨fun _ => rfl, hs.2.1⟩,
      List.forall_mem_cons.2 ⟨fun _ => List.mem_cons_self, fun j hj c => List.mem_cons_of_mem _ (hs.2.2 j hj c)⟩⟩
  · rw [guarded_other rfl, sure_bind]
    exact (S.round2 K i hi e l _ ⟨hs.1, trivial⟩).mono fun r hr => ⟨⟨hr.1.1, hs.2⟩, hr.2⟩

theorem guarded_step (hG : G.Valid) {l served} (hl : ∀ i, served i = true → i ∈ l ∧ i ∉ G.corrupt) (q : Call G)
    (s : G.Records × State G) {x} (hq : x = none → starts G sid q = false) (hd : diverts G sid msg served q = false)
    (hs : s.2.sessions.lookup sid = x ∧ Named sid (digestOf F pk msg) l s.1) :
    Sure F f K (fun r => r.2.2.sessions.lookup sid = x ∧ Named sid (digestOf F pk msg) l r.2.1) (guarded rule pk w q s) := by
  obtain ⟨records, s⟩ := s
  cases q with
  | round1 s' i Q m known =>
    rw [comp_round1 hG]
    split
    · next ok =>
      refine (sure_entry _ _ hs.1 hq).mono fun r hr => ⟨hr, ?_⟩
      show Named _ _ _ (if _ then _ else _)
      split
      case isFalse => exact hs.2
      refine ⟨List.forall_mem_cons.2 ⟨fun e => ?_, hs.2.1⟩, fun j hj c => List.mem_cons_of_mem _ (hs.2.2 j hj c)⟩
      obtain rfl : s' = sid := e
      by_cases em : m = msg
      · rw [em]
      · have := hl i (by simpa [diverts, em] using hd)
        exact ((approves_iff.1 ok).2 _ (hs.2.2 i this.1 this.2) rfl (.inr rfl)).symm
    · exact hs
  | _ =>
    rw [guarded_other rfl, sure_bind]
    exact (sure_entry _ _ hs.1 hq).mono fun r hr => ⟨hr, hs.2⟩

end Selection.Thr

namespace Selection.Protocol.Sanity
open Faest Selection.Thr
open Faest.Prog hiding pure bind

theorem signersKeepNoRecord : SignersKeepNoRecord := fun G hG ht p p' hp F f pk w msg msg' before between test hb => by
  simp only [probWith_eq, bind_eq, ex_bind]
  exact Mean.ex_eq (mean_twice hG ht hp (st := id) (into := fun _ s => s) (fun _ => (bind_pure' _).symm)
    (I₀ := fun s => s.sessions.lookup p.sid = none)
    (fun _ => sure_avoiding (fun q s hq hs => sure_entry q s hs fun _ => hq) hb rfl) (fun _ h => h)
    (fun _ _ _ _ => ⟨List.lookup_cons_self, trivial⟩)
    (fun pre coins => serves hG hp.1 rfl pre coins (V := fun _ _ => True) fun _ _ _ _ => trivial)
    (fun _ _ _ pre coins s hs => sure_simulate (I := fun s : State G => s.sessions.lookup p'.sid = some (pre, coins) ∧ True)
      (fun q s hs => (sure_entry q s hs.1 nofun).mono fun _ h => ⟨h, trivial⟩) _ ⟨hp.2.2.1 ▸ hs.1, trivial⟩)
    (fun pre coins => serves hG hp.2.1 rfl pre coins (V := fun _ _ => True) fun _ _ _ _ => trivial)
    fun r => ex F (test r) fun b => ind (b = true))

theorem callersApprove : CallersApprove := fun G hG ht p p' hp rule hr F f pk w msg before between test h1 h2 h3 => by
  have ha (Q) (hQ : Q ∈ [p.Q, p'.Q]) : Allowed (rule p.sid).rule p.sid Q := by
    rcases hr Q hQ with e | e | ⟨e, h⟩ <;> rw [e]
    · trivial
    · rfl
    · rw [count_members] at h; exact h
  simp only [probWith_eq, bind_eq, ex_bind, simulate_simulate]
  have := mean_twice (F := F) (f := f) hG ht hp (h := guarded rule pk w) (st := (·.2)) (into := fun s x => (s.1, x))
    (fun _ => guarded_other rfl _ _) (s₀ := ([], {}))
    (I₀ := fun s => s.2.sessions.lookup p.sid = none ∧ Named p.sid (digestOf F pk msg) [] s.1)
    (fun _ => sure_avoiding (fun q s hq hs => guarded_step hG (served := fun _ => false) nofun q s
      (fun _ => (Bool.or_eq_false_iff.1 hq).1) (Bool.or_eq_false_iff.1 hq).2 hs) (Count.union h1 h2) ⟨rfl, nofun, nofun⟩)
    (fun _ h => h.1) (fun _ _ _ h => ⟨List.lookup_cons_self, h.2⟩)
    (serves_guarded hG hp.1 (ha _ (by simp)))
    (fun _ b x pre coins s hs => (sure_avoiding (fun q s hq hs => guarded_step hG (x := some (pre, coins))
      (l := (G.members p.Q).reverseAux []) (fun i hi => by simpa [mem_members] using hi) q s nofun hq hs) (h3 b x) hs).mono
        fun r hr => ⟨hp.2.2.1 ▸ hr.1, hp.2.2.1 ▸ hr.2.1, nofun⟩)
    (serves_guarded hG hp.2.1 (hp.2.2.1 ▸ ha _ (by simp))) fun r => ex F (test r) fun b => ind (b = true)
  rw [← this.ex_eq]
  simp only [withPrf, guarded, bind_eq, pure_eq, simulate_bind, simulate_pure, ex_bind, ex_pure]

end Selection.Protocol.Sanity
