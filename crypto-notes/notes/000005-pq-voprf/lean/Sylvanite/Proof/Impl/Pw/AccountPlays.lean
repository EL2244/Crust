import Sylvanite.Spec.Code.Pw.AccountPlays
import Sylvanite.Proof.Impl.Pw.Porter
import Sylvanite.Proof.Impl.Pw.WebPlays
import Sylvanite.Spec.Passwords.AccountCode
import Sylvanite.Proof.Math.Passwords.AccountLin
/-! The game of AccountCode follows the game of AccountInd. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Sylvanite.Pw.Account HardenPlay Ind
open Web (Act)
open WebPlay (flaky ledger Shelf Lim answerC okDesk ShelfWf ev desk desk_start errV_errC errC)

variable {η K St SK : Type}

def Box.view (a : Box St) : Acct St :=
  ⟨a.book, a.who, a.record.map bV, a.renewal.map renewalV, fun g => (a.jobs g).map (·.map (Prod.map errandV id))⟩

structure Box.Wf (a : Box St) : Prop where
  told : ∀ u ∈ a.book.told, u.length < 2 ^ 32
  who : a.who.length < 2 ^ 20
  record : ∀ x ∈ a.record, Small x.val
  renewal : ∀ x ∈ a.renewal, RenewalWf x
  jobs : ∀ g j, some j ∈ a.jobs g → ErrandWf j.1

def SharedWf (s : Shared K) : Prop := (∀ d ∈ s.decoy, d.length = 32) ∧ ∀ k ∈ s.keys, k.1.length < 2 ^ 20

theorem answer_back {g j r} (h : okEvent (.answer g j r)) : failV bV (answerC r) = r := by
  rcases r with e | b
  · exact congrArg Except.error (errV_errC fun s x => h.2 s (x ▸ rfl))
  · exact congrArg Except.ok (bV_buf (h.1 b rfl))

theorem view_jobs (a : Box St) (g l) : (fun k => (Function.update a.jobs g l k).map (·.map (Prod.map errandV id))) =
    Function.update a.view.jobs g (l.map (·.map (Prod.map errandV id))) := by
  funext k; by_cases e : k = g <;> simp [e, Box.view]

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

abbrev After (x : Out × Box St × Shared K) (y : Out × Acct St × Shared K) : Prop :=
  x.1 = y.1 ∧ y.2.1 = x.2.1.view ∧ x.2.1.Wf ∧ y.2.2 = x.2.2 ∧ SharedWf x.2.2

/-- The machine's step `x` does what `p` does. -/
abbrev Does (x : Work η K St) (p : Harden.Web K → Act K St SK (Next St)) : Prop :=
  ∀ w v, WebIs w v → ∀ h l r, ShelfWf r → x h w l r ⦃ y h' l' r' =>
    ev H.ans (p v) (desk h.2 l r) h.1 = some ((nextV y, desk h'.2 l' r'), h'.1) ∧ NextWf y ∧ ShelfWf r' ⦄

variable {c : Harden.Cfg} {y : Final.Bytes} {d : Web.Desk} {k : ℕ} {s : Shared K} (hc : okCfg { c with decoy := y }) (hd : okDesk d)
  (hs : SharedWf s)
include hc hd hs

theorem run_agrees {a : Box St} (ha : a.Wf) (g r door v) {x p} (hx : Does H x p) :
    Agrees H.ans After (run { c with decoy := y } d k s a g r door v x) (Account.run c d y k s a.view g r door v p) := by
  unfold run Account.run
  refine Agrees.bind (web_agrees H hc hs.2) ?_
  rintro (_ | w) (_ | u) z
  · exact .pure ⟨rfl, rfl, ha, rfl, hs⟩
  · exact z.elim
  · exact z.elim
  intro h
  obtain ⟨⟨y, h', l', r'⟩, e, q, w₁, w₂⟩ := WP.spec_imp_exists (hx w u z (h, d.faults) _
    ⟨d.get, d.swap, fun x => if x = a.who then a.record else none, false⟩ fun n x e => by
      dsimp only at e; split_ifs at e; exacts [ha.record x e, nomatch e])
  rw [desk_start hd] at q
  have rc : (fun x => (if x = a.who then a.record else none).map bV) = fun x => if x = a.view.name then a.view.record else none := by
    funext x; by_cases c : x = a.who <;> simp [Box.view, c]
  rw [rc] at q
  refine ⟨_, _, h'.1, by simp only [e, Code.value_ok, Option.map_some]; rfl,
    (exec_map ..).trans (congrArg (Option.map _) q), rfl, ?_, ?_, rfl, hs⟩
  · rcases y with ⟨m, j⟩ | x | (_ | _) | _
    · simp only [Acct.after, nextV, Box.view, view_jobs, List.map_append]; rfl
    · simp only [Acct.after, nextV, show (renewalV x).handle.isSome = x.handle.isSome from Option.isSome_map ..]
      split_ifs <;> rfl
    all_goals obtain ⟨_, _, _, _ | _⟩ := r' <;> rfl
  · rcases y with ⟨m, j⟩ | x | y | _ <;> dsimp only
    · refine { ha with jobs := fun n i hi => ?_ }
      by_cases c : n = g
      · subst c
        simp only [Function.update_self, List.mem_append, List.mem_singleton, Option.some.injEq] at hi
        rcases hi with hi | rfl
        exacts [ha.jobs _ i hi, w₁.1]
      · exact ha.jobs n i (by simpa [c] using hi)
    · split_ifs
      exacts [{ ha with renewal := by rintro _ ⟨⟩; exact w₁ }, ha]
    all_goals
      split_ifs
      exacts [{ ha with record := w₂ _ }, ha]

theorem tests_agrees {a : Box St} (ha : a.Wf) (n r door) {q q'} (hx : Does H (begin I q) (Account.begin H.shape · q')) :
    Agrees H.ans After (tests I { c with decoy := y } d k s n a r door q)
      (Account.tests H.shape c d y k n s (offers k a.view r door) r door q') := by
  unfold tests Account.tests offers
  have log {a : Box St} (h : a.Wf) (l) : (a.note k l).Wf := { h with }
  rcases n.record with _ | ⟨v, g⟩ <;> dsimp only <;> split_ifs
  all_goals first
    | exact run_agrees H hc hd hs (log (log ha _) _) _ _ _ _ hx
    | exact run_agrees H hc hd hs (log ha _) _ _ _ _ hx
    | exact run_agrees H hc hd hs ha _ _ _ _ hx

theorem rest_agrees {e} {a : Box St} (he : okEvent e) (ha : a.Wf) :
    Agrees H.ans After (rest I { c with decoy := y } d k s e a) (Account.rest H.shape c d y k e a.view s) := by
  have idle : Agrees H.ans After (pure (none, a, s)) (pure (none, a.view, s)) := .pure ⟨rfl, rfl, ha, rfl, hs⟩
  have read {r y} (hr : okRef r) (g : a.book.read r = some y) : bV (buf y) = y := by
    rcases r with i | x
    exacts [bV_buf (ha.told y (List.mem_of_getElem? g)), bV_buf (hr y g)]
  have who : bV (buf a.who) = a.view.name := bV_buf (lt32 ha.who)
  have bg (q : porter.Visit) : Does H (begin I q) (Account.begin H.shape · (visitV q)) := fun w v z h l r hr =>
    WP.spec_mono (begin_spec H z h l r q hr) fun ⟨_, _, _, _⟩ g => ⟨g.1, g.2.1, g.2.2 ▸ hr⟩
  unfold rest Account.rest
  dsimp only
  rw [show a.view.book = a.book from rfl]
  split_ifs
  · cases e
    case named x =>
      dsimp only; split_ifs with g
      exacts [idle, .pure ⟨rfl, rfl, { ha with who := not_le.1 (not_or.1 g).2 }, rfl, hs⟩]
    all_goals exact idle
  rcases e with x | r | ⟨r, door⟩ | ⟨r, r'⟩ | _ | ⟨g, j, x⟩ | _ <;> dsimp only
  · exact idle
  · rcases e : a.book.read r with _ | pw
    · exact idle
    have := bg (.Enrol (buf a.who) (buf pw))
    simp only [visitV, who, read he e] at this
    exact run_agrees H hc hd hs (a := a.note k _) { ha with } _ _ _ _ this
  · rcases e : a.book.read r with _ | pw
    · exact idle
    have := bg (.Check (buf a.who) (buf pw))
    simp only [visitV, who, read he e] at this
    exact tests_agrees H hc hd hs ha _ _ _ this
  · rcases e : a.book.read r with _ | pw
    · exact idle
    rcases e' : a.book.read r' with _ | new
    · exact idle
    have := bg (.Change (buf a.who) (buf pw) (buf new))
    simp only [visitV, who, read he.1 e, read he.2 e'] at this
    exact tests_agrees H hc hd hs ha _ _ _ this
  · rw [show a.view.renewal = a.renewal.map renewalV from rfl]
    have hr := ha.renewal
    generalize a.renewal = z at hr ⊢
    rcases z with _ | x
    · exact idle
    rcases a.book.notes.next with _ | r
    · exact idle
    exact run_agrees H hc hd hs (a := Box.note { a with renewal := none } k _) { ha with renewal := nofun } _ _ _ _
      (x := fun h w l t => porter.renew (flaky I) ledger h w l x >>= fun o => .ok (o.1, o.2.1, o.2.2, t))
      (p := (Account.renew H.shape · (renewalV x))) fun w v z h l r t => WP.spec_bind (renew_spec H z h l r x (hr x rfl)) fun ⟨_, _, _⟩ g => (WP.spec_ok _).2 ⟨g.1, g.2, t⟩
  · have ej : (a.view.jobs g)[j]?.join = (a.jobs g)[j]?.join.map (Prod.map errandV id) := by
      simp only [Box.view, List.getElem?_map]; rcases (a.jobs g)[j]? with _ | _ | _ <;> rfl
    rw [ej]
    rcases e : (a.jobs g)[j]?.join with _ | ⟨job, r, door, v⟩
    · exact idle
    have mem := List.mem_of_getElem? (Option.join_eq_some_iff.1 e)
    have := run_agrees H (k := k) hc hd hs (a := { a with jobs := Function.update a.jobs g ((a.jobs g).set j none) })
      { ha with jobs := fun n i hi => by
                  by_cases c : n = g
                  · subst c; exact ha.jobs _ i ((List.mem_or_eq_of_mem_set
                      (show some i ∈ (a.jobs n).set j none by simpa using hi)).resolve_right nofun)
                  · exact ha.jobs n i (by simpa [c] using hi) } g r door v
      (x := fun h _ l t => porter.resume (flaky I) ledger shelf h l t job (answerC x)) (p := fun _ => resume x (errandV job))
      fun w v z h l t ht => by
        have := resume_spec H h l t job (ha.jobs g _ mem) (answerC x) ht
        rwa [answer_back he] at this
    have u : Box.view { a with jobs := Function.update a.jobs g ((a.jobs g).set j none) } =
        { a.view with jobs := Function.update a.view.jobs g ((a.view.jobs g).set j none) } := by
      simp only [Box.view, view_jobs, List.map_set]; rfl
    rw [u] at this
    exact this
  · exact .pure ⟨rfl, rfl, { ha with record := nofun }, rfl, hs⟩

omit hc in
theorem step_agrees {e} {a : Box St} (hc : okCfg c) (he : okEvent e) (ha : a.Wf) :
    Agrees H.ans After (step I (c, d, k, e) a s) (Account.step H.shape (c, d, k, e) a.view s) := by
  rw [step_eq]
  refine (secret_agrees H hs.1).bind ?_
  rintro decoy _ ⟨rfl, hy⟩
  have hs' (n) : SharedWf { s with decoy := some decoy, count := n } := ⟨by rintro _ ⟨⟩; exact hy, hs.2⟩
  by_cases lt : k < s.count
  · simp only [if_pos lt]; exact .pure ⟨rfl, rfl, ha, rfl, hs' _⟩
  simp only [if_neg lt]
  exact rest_agrees H (y := decoy) ⟨List.forall_mem_cons.2 ⟨hc.1 _ (.head _), List.forall_mem_singleton.2 (hy.trans_lt (by norm_num))⟩, hc.2⟩
    hd (hs' _) he ha

omit hc hd hs
theorem game_follows : Follows H.ans (game I H.ans) (clients H.shape).game
    fun s s' => (∀ n, s'.1 n = (s.1 n).view ∧ (s.1 n).Wf) ∧ s'.2 = s.2 ∧ SharedWf s.2 where
  init := .pure ⟨fun _ => ⟨rfl, nofun, Nat.two_pow_pos _, nofun, nofun, nofun⟩, rfl, nofun, nofun⟩
  tick _ _ _ h := h
  judge _ _ _ _ := rfl
  step := by
    have up {s : ℕ → Box St} {s' : ℕ → Acct St} {n x x'} (h : ∀ n, s' n = (s n).view ∧ (s n).Wf) (e : x' = x.view ∧ x.Wf) (k : ℕ) :
        Function.update s' n x' k = (Function.update s n x k).view ∧ (Function.update s n x k).Wf := by
      by_cases d : k = n
      · subst d; simpa using e
      · simpa [d] using h k
    rintro (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨s, h⟩ ⟨s', _⟩ q ⟨p, rfl, w⟩ <;> dsimp only at p w
    · refine .det ?_
      simp only [Clients.game, clients]
      by_cases ad : leakage.admits m i ((s n).book.shows m)
      swap; · erw [if_neg ad, if_neg (by rw [(p n).1]; exact ad)]; exact .pure ⟨rfl, p, rfl, w⟩
      erw [if_pos ad, if_pos (by rw [(p n).1]; exact ad)]
      rw [(p n).1]
      exact (step_agrees H q.2.1 w q.1 q.2.2 (p n).2).map fun _ _ z => ⟨congrArg some z.1, up p ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩
    · refine .det (.pure ⟨rfl, up p ⟨by simp only [clients, (p n).1]; rfl, { (p n).2 with told := fun x hx => ?_ }⟩, rfl, w⟩)
      rcases List.mem_append.1 hx with hx | hx
      exacts [(p n).2.told x hx, List.mem_singleton.1 hx ▸ q]
    · simp only [Clients.game, clients, Functor.map_map]
      refine .det ((Agrees.ask _).map ?_)
      rintro k _ rfl
      refine ⟨rfl, p, rfl, w.1, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact w.2 y hy
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact q
    · exact .det (.pure ⟨by simp only [clients, (p n).1]; rfl, p, rfl, w⟩)

section
open Final Code
variable (X : Setting) {M : Model Final.Bytes Pw.H} (N : M.Slices)

/-- **porter.rs on the core's API plays the game of AccountInd.** -/
theorem account_code : X.Same N (onPorter X) (clients X.shapes).game :=
  X.same N (clients_linear _) (fun O => ⟨_, @game_follows _ _ _ _ O (X.hs O) _ (X.spec O)⟩)
    fun _ _ => by constructor <;> simp only [onPorter, game]
end

omit [Hashing 𝒪] in
/-- Every password, answer and result of the ledger within these sizes is an input. -/
theorem inputs_onto :
    (∀ v : Buf, v.length < 2 ^ 32 → okRef (.inr (bV v)) ∧ buf (bV v) = v) ∧
    (∀ x : Res Buf, (∀ v, x = .Ok v → v.length < 2 ^ 32) → okEvent (.answer 0 0 (failV bV x)) ∧ answerC (failV bV x) = x) ∧
    ∀ x : U64, x.val < 2 ^ 64 ∧ u64 x.val = x := by
  have l (v : Buf) (h : v.length < 2 ^ 32) : (bV v).length < 2 ^ 32 := by simpa [bV, bytesV] using h
  have b (v : Buf) (h : v.length < 2 ^ 32) : buf (bV v) = v := alloc.vec.Vec.ext _ _ (bytesV_inj.1 (bV_buf (l v h)))
  have u (x : U64) : x.val < 2 ^ 64 ∧ u64 x.val = x := ⟨x.bv.isLt, UScalar.eq_of_val_eq (u64_val x.bv.isLt)⟩
  refine ⟨fun v h => ⟨by rintro _ ⟨⟩; exact l v h, b v h⟩, ?_, u⟩
  rintro (v | e) h
  · exact ⟨⟨by rintro _ ⟨⟩; exact l v (h v rfl), nofun⟩, congrArg _ (b v (h v rfl))⟩
  · cases e
    case Limited s => exact ⟨⟨nofun, by rintro _ ⟨⟩; exact (u s).1⟩, congrArg (core.result.Result.Err ∘ fail.Error.Limited) (u s).2⟩
    all_goals exact ⟨⟨nofun, nofun⟩, rfl⟩

end Sylvanite.Impl.Pw.AccountPlay
