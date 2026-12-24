import Refine.MoulinMajorityFull.Proof.JoinPlanKeysLate
open Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking
variable {G : Setup} {X : Tables} {K : Kem} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G} {H : Here G} {c p : Bytes} {x : Cut G}

theorem late_ask (keep : OutputShares) (y : Ask) (k : y.Ans → PostCommit G Unit) : late K keep (serve d keep) (.ask y k) >>= keyTail =
    serve d keep y >>= fun a => late K keep (serve d keep) (k a) >>= keyTail := by
  simp only [late, lateP, LawfulMonad.bind_assoc]
section
variable (hG : G.Ok) (ok : t.Ok) (z : t.attempts = 0) (hS : Stands t r H) (st : Static X d t r) (hx : H.l.cut c p = some x) {H' : Here G}
  (hK : Kept (landing X H c x) (headed X H c x) H') {keep key share k} (h : Sched t (.ask (.store key share) k) (r.heard X c p))
include hG ok z hS st hx hK h
theorem store_step (h₀ : Host) :
    let e := next X (Run.prog (late K keep (serve d keep) (.ask (.store key share) k) >>= keyTail) H') (stepLine h₀)
    r.Stores ∧ (h₀.Refuses r.storedUnder → ∃ L, e = .done (.error .disk) L) ∧ (¬ h₀.Refuses r.storedUnder → ∃ h₁, Wrote X d (r.heard X c p) h₀ h₁ ∧
      (h₀.fault 2 = false → ∃ L, e = .done (.error .disk) L ∧ L.host = some h₁) ∧
      (h₀.fault 2 = true → ∃ m k' L, e = .wait (some m) k' L ∧ L.host = some h₁ ∧ LateK X K d t ((r.heard X c p).kept t m) k' ∧
        m.length ≠ 1 ∧ m ≠ [])) := by
  obtain ⟨e1, e2, e3⟩ := heard_kind (X := X) (r := r) c p
  obtain ⟨s', rho, T, ech, key', hk⟩ := h
  obtain rfl : k = fun _ => .send { echo := ech } fun _ _ => .ask (.report key') .done := funext fun _ => hk
  have s : r.Stores := by unfold RunOf.Stores at s' ⊢; rwa [e1, e2] at s'
  have k5 : r.kind ≠ 5 := by have := s.1; omega
  have run := hS.run k5
  obtain ⟨home, origin⟩ := st.2 (by have := s.1; omega)
  have rh : (storedAt X d key (share keep) H').rh = r.storedUnder := home.symm
  have dg : H'.l.digest = (r.heard X c p).transcript := by rw [hK.1, (hS.digest ok k5 hx).2]
  have es : H'.l.party = r.party := by rw [hK.1]; exact hS.party
  intro e
  obtain ⟨e', ee, ev⟩ : ∃ e', e = e' ∧ e' = e := ⟨_, rfl, rfl⟩
  unfold e at ev
  rw [late_ask, next_run_bind, show serve d keep (.store key share) = store d key (share keep) from rfl, store_next] at ev
  simp only [Line.lacks, Line.create, Line.onHost, Bool.false_eq_true, if_false, rh] at ev
  replace ee := ee.trans ev
  clear ev
  refine ⟨s, fun u => ?_, fun u => ?_⟩
  · rw [ee]
    cases b : h₀.lacks (fix 64 r.storedUnder)
    · exact ⟨_, rfl⟩
    · have : ∀ y, h₀.create (fix 64 r.storedUnder) y = (false, h₀) := fun y =>
        if_neg fun a => by rcases u with u | u; exacts [absurd (b.symm.trans u) nofun, absurd (a.2.symm.trans u) nofun]
      simp only [if_true, this, Bool.false_eq_true, if_false]; exact ⟨_, rfl⟩
  have b : h₀.lacks (fix 64 r.storedUnder) = true := by simpa using fun a => u (.inl a)
  have made (y) : h₀.create (fix 64 r.storedUnder) y = (h₀.fault 2, { h₀ with files := Function.update h₀.files (fix 64 r.storedUnder) (some y) }) :=
    if_pos ⟨(Bool.and_eq_true_iff.1 b).1, by simpa using fun a => u (.inr a)⟩
  simp only [b, if_true, made] at ee
  refine ⟨_, ⟨by rw [heard_static.1]; exact u, key, share keep, H', rho, T, dg, es.trans e3.symm, rh.trans heard_static.1.symm,
    by rw [heard_static.1]⟩, fun a => ?_, fun a => ?_⟩
  · rw [ee, a]; exact ⟨_, rfl, rfl⟩
  rw [ee, a]
  simp only [if_true]
  generalize hH : ({ H' with report := (storedAt X d key (share keep) H').report } : Here G) = H₂
  have l₂ : H₂.l = H'.l := hH ▸ rfl
  have en : H₂.l.n = storesAt r.kind := by rw [l₂, hK.1, ← s.2]; exact run.2.1
  have et : H₂.l.task = t := by rw [l₂, hK.1]; exact hS.task
  have tr : H₂.l.attempts = 0 := by rw [l₂, hK.1]; exact run.1
  have sd : H₂.seeds = H.seeds := hH ▸ hK.2.1
  have br : H₂.bare = H.bare := hH ▸ hK.2.2.1
  obtain ⟨A, hA, mem, len⟩ := stored_field hG ok hS.kind' st.1 s.1
  have hf : (H₂.staged .other).l.fields = [.echo "stored" A A] := by
    show (if H₂.l.attempts = 0 then H₂.l.task.rounds.getD H₂.l.n [] else _) = _
    rw [if_pos tr, et, en, hA]
  have mem' : (H₂.staged .other).l.party ∈ A := by show H₂.l.party ∈ A; rw [l₂, es]; exact mem
  obtain ⟨m, hm, h1, ml⟩ := message_ends (X := X) (H := H₂.staged .other) {} (br.trans hS.bare)
    fun _ => ⟨by show H₂.l.n ≠ 0; rw [en]; unfold storesAt; split <;> omega, sd ▸ run.2.2.2.2⟩
  replace ml : m.length = _ + 32 * (A.erase _).length := ml _ hf mem'
  rw [List.length_erase_of_mem mem'] at ml
  rw [Refused.late_send, LawfulMonad.bind_assoc, round_next _ (hm _), if_neg (by unfold lastOf; rw [hf]; simp [mem']),
    if_pos ⟨.echo "stored" A A, by rw [hf]; simp, mem'⟩]
  have kept : (r.heard X c p).kept t m = { r.heard X c p with round := (r.heard X c p).round + 1, named := (r.heard X c p).transcript } :=
    if_pos s'
  refine ⟨m, _, _, rfl, rfl, ⟨sentAt H₂ {} ech false false .other, keep, fun _ _ => .ask (.report key') .done,
    hS.next ok hx _ (link_next (L := H₂.l) (l₂ ▸ hK.1) ..) sd br (absurd · k5) (fun h => h.1 (k_zero ok z)), st.heard.kept _, ?_,
    fun c p φ => congrArg (Run.prog · _) (answer_reply ..), .inl ⟨?_, rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩⟩, h1,
    fun a => by rw [a] at ml; simp only [List.length_nil] at ml; omega⟩
  · have kind := hS.kind'; have := s.1; have := s.2
    rw [kept]; show _ < _ + 1; rw [e2]
    cases t <;> simp only [passAt, storesAt, Kind] at * <;> split_ifs at * <;> omega
  · rw [kept]; exact ⟨s'.1, congrArg (· + 1) s'.2⟩
  · rw [kept, ← hH]
    show encode [(storedAt X d key (share keep) H').rh, H'.l.digest, _, _, _, d.origin] =
      encode [(r.heard X c p).storedUnder, _, _, _, _, (r.heard X c p).origin]
    rw [rh, dg, rho, T, heard_static.1, heard_static.2.1, origin]
    rfl
end
theorem not_tested (ok : t.Ok) (z : t.attempts = 0) (hS : Stands t r H) : ¬ r.Tested := by
  have := kinds hS.kind' z ok; unfold RunOf.Tested; omega
theorem after_sched {I} (hI : ∀ r k, LateK X K d t r k → I r k) (hG : G.Ok) (ok : t.Ok) (z : t.attempts = 0) (hS : Stands t r H)
    (st : Static X d t r) (hx : H.l.cut c p = some x) {H' : Here G} (hK : Kept (landing X H c x) (headed X H c x) H')
    (pass : passAt t < r.round) {keep} (F : PostCommit G Unit) (h : Sched t F (r.heard X c p)) (h₀ : Host) :
    After X keyView d t I r c p (fun h => next X (Run.prog (late K keep (serve d keep) F >>= keyTail) H') (stepLine h)) h₀ := by
  have nt := not_tested ok z hS
  have ks := kinds hS.kind' z ok
  have nw : ¬ r.Wide := fun w => by
    have kind := hS.kind'; have := w.1; have : _ = 23 := w.2
    cases t <;> simp only [passAt, Kind] at * <;> (try split_ifs at *) <;> omega
  obtain ⟨e1, e2, e3⟩ := heard_kind (X := X) (r := r) c p
  induction F with
  | done => exact h.elim
  | fail => exact ⟨rfl, rfl, (absurd · nt), fun u => h (by unfold RunOf.Reports at u ⊢; rwa [e1, e2])⟩
  | send s k =>
    unfold After
    dsimp only
    obtain ⟨ns, nr, ⟨u, m, H₂, e, h1⟩ | ⟨u, m, k', e, i, h1, -⟩⟩ := send_step (K := K) (keep := keep) ok z hS st hx (H' := H')
      (by rw [hK.1]) hK.2.1 hK.2.2.1 pass.le h (stepLine h₀) <;> rw [e]
    · exact ⟨rfl, h1, (absurd · nt), u⟩
    · refine ⟨hI _ _ i, fun v => ?_, h1, fun v => ?_, h₀, rfl, by rw [if_neg ns, if_neg nw]⟩
      · rcases v with v | v | v
        exacts [nr v, by omega, by omega]
      · rcases v with v | v | v
        exacts [by omega, absurd v ns, absurd v nw]
  | ask y k ih =>
    cases y with
    | matrix rho =>
      simp only [late_ask, fun L => next_run_bind_ok X (g := fun a => late K keep (serve d keep) (k a) >>= keyTail)
        (show EndsR X (serve d keep (.matrix rho)) H' L _ L from endsR_lift (endsP_query (ends_ora _ L)))]
      exact ih _ (h _)
    | weights rid ω =>
      simp only [late_ask, fun L => next_run_bind_ok X (g := fun a => late K keep (serve d keep) (k a) >>= keyTail)
        (show EndsR X (serve d keep (.weights rid ω)) H' L _ L from endsR_lift (endsP_query (ends_ora _ L)))]
      exact ih _ (h _)
    | store key share =>
      have step := store_step (K := K) (keep := keep) hG ok z hS st hx hK h
      obtain ⟨s, a, b⟩ := step h₀
      unfold After
      dsimp only at *
      by_cases u : h₀.Refuses r.storedUnder
      · obtain ⟨L, e⟩ := a u
        rw [e]; exact ⟨s, (absurd u ·)⟩
      obtain ⟨h₁, w, no, yes⟩ := b u
      cases f2 : h₀.fault 2
      · obtain ⟨L, e, eh⟩ := no f2
        rw [e]
        refine ⟨s, fun _ => ⟨rfl, ?_, h₁, eh, w⟩⟩
        obtain ⟨_, -, -, yes⟩ := (step { h₀ with fault := fun _ => true }).2.2 (by
          rintro (v | v)
          · exact u (.inl (by simp only [Host.lacks, Bool.and_true] at v; simp [Host.lacks, v]))
          · cases v)
        obtain ⟨m, k', L, e, -⟩ := yes rfl
        exact ⟨m, k', L, e⟩
      · obtain ⟨m, k', L, e, eh, i, h1, ne⟩ := yes f2
        rw [e]
        refine ⟨hI _ _ i, fun v => ?_, h1, fun _ => ne, h₁, eh, by rw [if_pos s]; exact ⟨rfl, w⟩⟩
        have := s.1; have := s.2
        rcases v with v | v | v
        exacts [by have := v.2; omega, by omega, by unfold storesAt at *; split_ifs at * <;> omega]
    | _ => exact h.elim
theorem keys_turn {I} (hI : ∀ r k, LateK X K d t r k → I r k) (hG : G.Ok) (ok : t.Ok) (z : t.attempts = 0) {k} (h : LateK X K d t r k)
    (c p φ) (h₀ : Host) (hs : h₀.sound = true) : Turn X keyView d t I r k c p φ h₀ := by
  obtain ⟨H, keep, kf, hS, st, pass, hk, flow⟩ := h
  have ks := kinds hS.kind' z ok
  have run := hS.run (by omega)
  have three := Keep.Core.passAt_pos t
  refine turn_of hS ok (fun p => hk c p φ) (absurd · (not_tested ok z hS)) (fun u => ?_) (fun p x hx _ h _ => ?_) h₀ hs
  · refine ⟨(flow.resolve_right fun v => v.1 u).2.1, ?_⟩
    obtain ⟨A, hA, -⟩ := stored_field hG ok hS.kind' st.1 u.1
    exact ⟨_, A, A, by rw [Link.fields, if_pos run.1, hS.task, show H.l.n = storesAt r.kind by have := u.2; omega, hA]⟩
  have tail (L) := next_run_bind_ok X (g := fun y => late K keep (serve d keep) (kf y.1 y.2) >>= keyTail)
    (tail_late X K (landing X H c x) (headed X H c x) L (hk := by rw [show (headed X H c x).l.task = t from hS.task]; exact k_zero ok z)
      (by show 2 ≤ H.l.n; rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;>
        simp only [passAt, ↓reduceIte, Nat.add_one_ne_zero] at pass <;> omega) fun u => by
        have a : H.l.n = 22 := u.1
        have b := u.2
        rw [show (headed X H c x).l.task = t from hS.task] at b
        rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;>
          simp only [passAt, ↓reduceIte, Nat.add_one_ne_zero] at pass b <;> first | omega | cases b)
  simp only [tail]
  rcases flow with ⟨u, -, rep, flow⟩ | ⟨-, flow⟩
  · obtain ⟨key, e⟩ := flow (commonL X H x c) (headList X c H x)
    rw [e]
    refine ⟨rfl, Nat.zero_ne_one, (absurd · (not_tested ok z hS)), u, rep.trans ?_⟩
    obtain ⟨-, -, -, rho, T⟩ := heard_heard (X := X) (c := c) (p := p) (r := r) (by omega)
    have : ¬ (r.kind = 1 ∧ (r.round = 25 ∨ r.round = 27)) := fun v => by have := u.2; rw [v.1] at this; simp only [storesAt, if_true] at this; omega
    unfold RunOf.report
    rw [heard_static.1, heard_static.2.1, heard_static.2.2, rho, T, if_neg (by omega), if_neg (by omega)]
  · exact after_sched hI hG ok z hS st hx.1 (kept_late _) pass _ (flow _ _ _ _ (fun sp k1 v hv => fitted_eq hS st k1 hx.1
      (by rwa [headList, sp] at hv)) (heard_heard (by omega))) h
theorem keys_plan (hG : G.Ok) (ok : t.Ok) (z : t.attempts = 0) (share : Vals) (F : Here G → PostCommit G Unit) {rho T}
    (hF : ∀ (r : RunOf G) (H : Here G), H.l.task = t → H.l.party = r.party → Kind t r → r.party ∈ t.parties ∪ t.receivers → r.round = passAt t →
      (r.kind = 4 → r.rho = rho ∧ r.t = T) → Sched t (F H) r ∧ ∃ s k, F H = .send s k)
    {rest : Last (PrepResult G) → Run G (Last Bytes)} (e1 : ∀ m, rest (.last m) = lift (halt .fail)) (e2 : ∀ κ, rest (.done κ) = do
      let keep ← pass κ share
      let H ← get
      late K keep (serve d keep) (F H) >>= keyTail)
    (kind : Kind t r) (st : Static X d t r) (key : r.kind = 4 → r.rho = rho ∧ r.t = T) (hf : r.round = 1) {l m k l'}
    (e : next X (Run.prog (startRun K d rest) (Here.begin r.party t r.parts)) l = .wait m k l') : RoundPlan X keyView d t r k := by
  let P (r : RunOf G) := Static X d t r ∧ (r.kind = 4 → r.rho = rho ∧ r.t = T)
  have heard {r : RunOf G} (c p) (h : r.kind = 4 → r.rho = rho ∧ r.t = T) (u : (r.heard X c p).kind = 4) :
      (r.heard X c p).rho = rho ∧ (r.heard X c p).t = T := by
    rw [(heard_kind c p).1] at u
    obtain ⟨-, -, -, a, b⟩ := heard_heard (X := X) (c := c) (p := p) (r := r) (by omega)
    rw [a, b, if_neg (by omega), if_neg (by omega)]; exact h u
  refine ⟨fun r k => EarlyI K t P (fun _ => True) rest r k ∨ LateK X K d t r k, .inl (early_start hG ok st.1 d hf
    (by have := kinds kind z ok; omega) kind ⟨st, key⟩ (endsIn_true _) (fun m => .inl (e1 m)) e), fun r k h => ⟨?_, fun c p φ h₀ hs => ?_⟩⟩
  · rcases h with ⟨H, -, -, hS, -⟩ | ⟨H, -, -, hS, -⟩ <;> have := hS.kind' <;> cases t <;> exact this
  rcases h with h | h
  swap
  · exact keys_turn (fun _ _ => .inr) hG ok z h c p φ h₀ hs
  refine early_turn ok (fun _ _ => .inl) ?_ (fun r c p m h _ => ⟨h.1.heard.kept m, ?_⟩) (fun m => .inl (e1 m)) (k_zero ok z) h c p φ h₀ hs
  · intro r H c p x κ H' L hS k5 hP _ hf hx hK
    obtain ⟨a1, a2, a3⟩ := heard_kind (X := X) (r := r) c p
    have ps : EndsR X (pass κ share) H' L (.ok (enterKeep H'.l.task H'.l.party (passOut κ H'.l.party H'.l.task H'.own) H'.wide share, { H' with l := { H'.l with runBelow := .inr 0 } })) L := by
      have hk : H'.l.task.slots = 0 := by
        rw [show H'.l.task = t by rw [hK.1]; exact hS.task]
        rcases t with ρ | ⟨S, key, ⟨K, k, w⟩⟩ | ⟨S, key, ρ⟩
        · rfl
        · have : 4 ≤ K := ok.2.2.2.1; have : K = 0 := z; omega
        · rfl
      unfold EndsR Run.prog; rw [pass_run, Here.passed_of hk]; exact endsP_pure _ _
    rw [e2, next_run_bind_ok X ps, next_run_bind_ok X (endsR_get _ L)]
    obtain ⟨sc, s, k, es⟩ := hF (r.heard X c p) { H' with l := { H'.l with runBelow := .inr 0 } } (by show H'.l.task = t; rw [hK.1]; exact hS.task)
      (by show H'.l.party = _; rw [hK.1, a3]; exact hS.party) (by have := hS.kind'; unfold Kind at *; rwa [a1, a3]) (a3 ▸ hP.1.1)
      (a2.trans hf) (heard c p hP.2)
    rw [es] at sc ⊢
    obtain ⟨-, -, ⟨u, -⟩ | ⟨-, m, k', e, i, h1, w⟩⟩ := send_step (K := K) ok z hS hP.1 hx (H' := { H' with l := { H'.l with runBelow := .inr 0 } })
      (by show ({ H'.l with runBelow := .inr 0 } : Link G) = _; rw [hK.1]) hK.2.1 hK.2.2.1 hf.ge sc L
    · have kind := hS.kind'; have := u.1; have := u.2
      cases t <;> simp only [passAt, Kind] at * <;> omega
    · refine ⟨m, k', e, .inr i, h1, fun u => w ⟨u, ?_⟩⟩
      have kind := hS.kind'
      cases t <;> simp only [passAt, Kind] at * <;> (try split_ifs at *) <;> first | exact hf | omega
  · have := heard c p h.2
    unfold RunOf.kept; split_ifs <;> exact this
end Refine.MoulinMajorityFull.Send
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Send
variable {G : Setup} (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {r : RunOf G} {l m l'}
include hG
theorem key_plan' {ρ : ℕ} (ht : (Task.keygen ρ : MoulinMajority.Task G).Ok) (hj : r.party ∈ G.members ρ) (hk : r.kind = 1) (hf : r.round = 1)
    (home : r.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee])) (origin : r.origin = d.origin) {k}
    (e : next X (Run.prog (startRun K d (keyRest K d)) (Here.begin r.party (.keygen ρ) r.parts)) l = .wait m k l') :
    RoundPlan X keyView d (.keygen ρ) r k :=
  keys_plan hG ht rfl 0 (fun H => keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0) (rho := 0) (T := 0)
    (fun r H a b k m f _ => ⟨by rw [a, b]; exact sched_keygen (by simpa [Task.parties, Task.receivers, Setup.members] using m) k f, _, _, rfl⟩)
    (fun _ => rfl) (fun _ => rfl) hk ⟨mem_union_left _ hj, fun _ => ⟨home, origin⟩⟩ (by omega) hf e
theorem reshare_plan' {S key ρ} (ht : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) (hj : r.party ∈ S ∪ G.members ρ)
    (hk : r.kind = if r.party ∈ S then 3 else 4) (hf : r.round = 1) (key' : KeyInfo) (ρ' : ℕ)
    (new : r.party ∉ S → r.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee]) ∧ r.origin = d.origin ∧ r.rho = key'.rho ∧ r.t = key'.t)
    {k} (e : next X (Run.prog (startRun K d (reshareRest K d key' ρ')) (Here.begin r.party (.reshare S key ρ) r.parts)) l = .wait m k l') :
    RoundPlan X keyView d (.reshare S key ρ) r k :=
  keys_plan hG ht rfl d.share (fun H => resharing H.l.task H.l.party key' ρ' 0) (rho := key'.rho) (T := key'.t)
    (fun r H a b k _ f n => ⟨by rw [a, b]; exact sched_resharing k f fun u => n (k.trans (if_neg u)), _, _, rfl⟩)
    (fun _ => rfl) (fun _ => rfl) hk ⟨hj, fun u => let v := new fun w => u (hk.trans (if_pos w)); ⟨v.1, v.2.1⟩⟩
    (fun u => (new fun w => by rw [if_pos w] at hk; omega).2.2) hf e
end Refine.MoulinMajorityFull
