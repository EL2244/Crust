import Sylvanite.Proof.Math.Passwords.AccountSteps
import Sylvanite.Spec.Passwords.AccountInd
/-! The accounts use each session once and call no server. -/
namespace Sylvanite.Pw.Account
open Final Harden Web Ind Function
variable {K S St SK K' St' SK' α : Type} {F : Maps K St SK K' St' SK'} (shape : Bytes → Option Shape)

def Acct.map (f : St → St') (a : Acct St) : Acct St' :=
  { a with jobs := fun g => (a.jobs g).map (Option.map (Prod.map (Job.map f) id)) }
def Shared.map (f : K → K') (s : Shared K) : Shared K' := { s with keys := s.keys.map (Prod.map id f) }
def era (l : List (Option (Job St × Ref × Door × ℕ))) : List St := l.flatMap fun j => j.elim [] (·.1.held)
/-- The sessions of the eras below `N`. -/
def Acct.held (N : ℕ) (a : Acct St) : List St := (List.range N).flatMap fun g => era (a.jobs g)

def Acct.note (a : Acct St) (k : ℕ) (l : List Account.Entry) : Acct St := { a with book.log := l.map (k, ·) ++ a.book.log }
def Acct.after (a : Acct St) (k g : ℕ) (r : Ref) (door : Door) (v : ℕ) (o : Except Why (Next St) × Desk) : Acct St :=
  match o.1 with
  | .ok (.send _ j) => { a with jobs := update a.jobs g (a.jobs g ++ [some (j, r, door, v)]) }
  | .ok (.passed x) => if door = .moves then Acct.note { a with renewal := some x } k [.pass v r x.handle.isSome] else a
  | _ => if o.2.stored then Acct.note { a with record := o.2.records a.name } k [.store g] else a

theorem after_jobs (a : Acct St) (k g r d v o) : (a.after k g r d v o).jobs = match o.1 with
    | .ok (.send _ j) => update a.jobs g (a.jobs g ++ [some (j, r, d, v)])
    | _ => a.jobs := by
  obtain ⟨_ | _ | _ | _, _⟩ := o <;> simp only [Acct.after] <;> split_ifs <;> rfl

theorem after_map (f : St → St') (a : Acct St) (n g r d v o) :
    (a.map f).after n g r d v (Prod.map (Except.map (Next.map f)) id o) = (a.after n g r d v o).map f := by
  have u (j) : update (a.map f).jobs g ((a.map f).jobs g ++ [some (Job.map f j, r, d, v)]) =
      fun k => (update a.jobs g (a.jobs g ++ [some (j, r, d, v)]) k).map (Option.map (Prod.map (Job.map f) id)) := by
    funext k; by_cases e : k = g <;> simp [e, Acct.map]
  obtain ⟨_ | _ | _ | _, k⟩ := o <;> simp only [Acct.after, Prod.map, Except.map, Next.map, id, u] <;>
    first | rfl | (split_ifs <;> rfl)

theorem held_update {N g} (h : g < N) (j : ℕ → List (Option (Job St × Ref × Door × ℕ))) (x) :
    ((List.range N).flatMap fun k => era (update j g x k)).Perm (era x ++ ((List.range N).erase g).flatMap fun k => era (j k)) := by
  refine ((List.perm_cons_erase (List.mem_range.2 h)).flatMap_right _).trans ?_
  rw [List.flatMap_cons, update_self]
  refine .of_eq (congrArg _ (List.flatMap_congr fun k hk => ?_))
  rw [update_of_ne ((List.nodup_range.mem_erase_iff.1 hk).1)]

theorem held_more (j : ℕ → List (Option (Job St × Ref × Door × ℕ))) (N g x) :
    ((List.range N).flatMap fun k => era (update j g (j g ++ [some x]) k)).Subperm
      (x.1.held ++ (List.range N).flatMap fun k => era (j k)) := by
  by_cases h : g < N
  · have := held_update h j (j g)
    rw [update_eq_self] at this
    refine ((held_update h j _).trans ?_).subperm.trans (this.symm.append_left _).subperm
    simp only [era, List.flatMap_append, List.flatMap_singleton, Option.elim, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · rw [List.flatMap_congr fun k hk => by rw [update_of_ne (by have := List.mem_range.1 hk; omega)]]
    exact (List.sublist_append_right ..).subperm

theorem held_mono {N N'} (h : N ≤ N') (a : Acct St) : (a.held N).Sublist (a.held N') :=
  (List.range_sublist.2 h).flatMap _

section
variable (c : Cfg) (d : Desk) (x : Bytes) (k : ℕ)
def run (s : Shared K) (a : Acct St) (g : ℕ) (r : Ref) (door : Door) (v : ℕ) (p : Web K → Act K St SK (Next St)) :
    Hon K St SK (Out × Acct St × Shared K) := do
  let .ok w ← ({ c with decoy := x }.web s.keys).run | pure (none, a, s)
  (fun o => (some (Next.seen door o.1, o.2.written, o.2.stored), a.after k g r door v o, s)) <$>
    (p w).run { d with records := fun x => if x = a.name then a.record else none, written := [], stored := false }
def sets (n : Notes) (s : Shared K) (a : Acct St) (l : List Account.Entry) (r : Ref) (p : Web K → Act K St SK (Next St)) :=
  run c d x k s (a.note k (l ++ .offer r :: if n.era = none then [.era] else [])) (n.era.getD k) r .seen 0 p
def tests (n : Notes) (s : Shared K) (a : Acct St) (r : Ref) (door : Door) (q : Web.Ask) :
    Hon K St SK (Out × Acct St × Shared K) :=
  match n.record with
  | none => run c d x k s (a.note k (if n.unknown = none then [.unknown] else [])) (n.unknown.getD k) r door 0 (begin shape · q)
  | some (v, g) => run c d x k s a g r door v (begin shape · q)
def offers (a : Acct St) (r : Ref) (door : Door) : Acct St := if door = .moves then a.note k [.offer r] else a
def rest (e : Event) (a : Acct St) (s : Shared K) : Hon K St SK (Out × Acct St × Shared K) :=
  let b := a.book
  let n := a.book.notes
  let idle : Hon K St SK (Out × Acct St × Shared K) := pure (none, a, s)
  if !n.named then
    match e with
    | .named y =>
      if y ∈ s.names ∨ 2 ^ 20 ≤ y.length then idle else
      pure (none, Acct.note { a with name := y } k [.named], { s with names := y :: s.names })
    | _ => idle
  else match e with
    | .named _ => idle
    | .enrol r => (b.read r).elim idle fun pw => sets c d x k n s a [] r (begin shape · (.enrol a.name pw))
    | .check r door => (b.read r).elim idle fun pw => tests shape c d x k n s (offers k a r door) r door (.check a.name pw)
    | .change r r' => (b.read r).elim idle fun pw => (b.read r').elim idle fun new =>
      tests shape c d x k n s (offers k a r' .moves) r' .moves (.change a.name pw new)
    | .renew =>
      a.renewal.elim idle fun y => n.next.elim idle fun r =>
        sets c d x k n s { a with renewal := none } [.renewed] r (renew shape · y)
    | .answer g j y =>
      (a.jobs g)[j]?.join.elim idle fun job =>
        run c d x k s { a with jobs := update a.jobs g ((a.jobs g).set j none) } g job.2.1 job.2.2.1 job.2.2.2
          fun _ => resume y job.1
    | .lose => pure (none, Acct.note { a with record := none } k [.lose], s)
theorem step_eq (e) (a : Acct St) (s : Shared K) : (step shape (c, d, k, e) a s : Hon K St SK _) =
    s.decoy.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure >>= fun x =>
      if k < s.count then pure (none, a, { s with decoy := some x }) else
      rest shape c d x k e a { s with decoy := some x, count := k + 1 } := rfl
end

theorem nat_step (i) (a : Acct St) (s : Shared K) : Nat' F (Prod.map id (Prod.map (Acct.map F.st) (Shared.map F.k)))
    (step shape i a s) (step shape i (a.map F.st) (s.map F.k)) := by
  obtain ⟨c, d, k, e⟩ := i
  rw [step_eq, step_eq]
  refine Nat'.bind (m := id) (.elim_id _ (.rand _) fun _ => .pure' rfl) fun x => .ite (fun _ => .pure' rfl) fun _ => ?_
  change Nat' F _ (rest shape c d x k e a { s with decoy := some x, count := k + 1 })
    (rest shape c d x k e _ (Shared.map F.k { s with decoy := some x, count := k + 1 }))
  generalize ({ s with decoy := some x, count := k + 1 } : Shared K) = s₁
  have h (a : Acct St) (g r door v) {p p'} (h : ∀ w, NatA F (Next.map F.st) (p w) (p' (w.map F.k))) :
      Nat' F (Prod.map id (Prod.map (Acct.map F.st) (Shared.map F.k))) (run c d x k s₁ a g r door v p)
        (run c d x k (s₁.map F.k) (a.map F.st) g r door v p') := by
    refine (Nat'.run (nat_web _ _)).bind ?_
    rintro (_ | w)
    · exact .pure' rfl
    · refine (h w _).map fun o => Prod.ext ?_ (Prod.ext (after_map ..) rfl)
      obtain ⟨_ | _ | _ | _, _⟩ := o <;> rfl
  have ht (n r door q) : Nat' F (Prod.map id (Prod.map (Acct.map F.st) (Shared.map F.k)))
      (tests shape c d x k n s₁ (offers k a r door) r door q)
      (tests shape c d x k n (s₁.map F.k) (offers k (a.map F.st) r door) r door q) := by
    rw [show offers k (a.map F.st) r door = (offers k a r door).map F.st by unfold offers; split_ifs <;> rfl]
    unfold tests
    rcases n.record with _ | ⟨v, g⟩
    exacts [h (Acct.note _ k _) _ _ _ _ fun _ => nat_begin shape _ _, h _ _ _ _ _ fun _ => nat_begin shape _ _]
  have hi : Nat' F (Prod.map id (Prod.map (Acct.map F.st) (Shared.map F.k))) (pure (none, a, s₁))
      (pure ((none : Out), a.map F.st, s₁.map F.k)) := .pure' rfl
  unfold rest
  refine .ite (fun _ => ?_) fun _ => ?_
  · cases e
    case named => exact .ite (fun _ => hi) fun _ => .pure' rfl
    all_goals exact hi
  cases e
  case named => exact hi
  case lose => exact .pure' rfl
  case enrol => exact .elim_id _ hi fun _ => h (Acct.note a k _) _ _ _ _ fun _ => nat_begin shape _ _
  case check => exact .elim_id _ hi fun _ => ht ..
  case change => exact .elim_id _ hi fun _ => .elim_id _ hi fun _ => ht ..
  case renew =>
    exact .elim_id _ hi fun _ => .elim_id _ hi fun _ =>
      h (Acct.note { a with renewal := none } k _) _ _ _ _ fun _ => nat_renew shape _ _
  case answer g j r =>
    have e : ((a.map F.st).jobs g)[j]?.join = (a.jobs g)[j]?.join.map (Prod.map (Job.map F.st) id) := by
      simp only [Acct.map, List.getElem?_map]; rcases (a.jobs g)[j]? with _ | _ | _ <;> rfl
    simp only [e]
    refine .elim _ hi fun job => ?_
    have := h { a with jobs := update a.jobs g ((a.jobs g).set j none) } g job.2.1 job.2.2.1 job.2.2.2
      (p := fun _ => resume r job.1) (p' := fun _ => resume r (job.1.map F.st)) fun _ => nat_resume r _
    have u : update (a.map F.st).jobs g (((a.map F.st).jobs g).set j none) =
        (Acct.map F.st { a with jobs := update a.jobs g ((a.jobs g).set j none) }).jobs := by
      funext k; by_cases z : k = g <;> simp [z, List.map_set, Acct.map]
    rw [u]; exact this

theorem tr_step (i) (a : Acct (S × ℕ)) (s : Shared K) (N) : ∃ N', N ≤ N' ∧
    Tr (a.held N') (step shape i a s : Hon K _ SK _) fun o => o.2.1.held N' := by
  obtain ⟨c, d, k, e⟩ := i
  refine ⟨N + (match e with | .answer g .. => g + 1 | _ => 0), by omega, ?_⟩
  generalize hN : N + _ = N'
  rw [step_eq]
  refine .calm_bind (.elim _ (.rand _) fun _ => .pure' (.refl _)) fun x => ?_
  split_ifs
  · exact .pure' (.refl _)
  generalize ({ s with decoy := some x, count := k + 1 } : Shared K) = s₁
  have h (a : Acct (S × ℕ)) (g r door v) {p : _ → Act K _ SK _} {pre} (h : ∀ w, TrA pre (p w) Next.held) :
      Tr (pre ++ a.held N') (run c d x k s₁ a g r door v p) fun o => o.2.1.held N' := by
    refine .calm_bind (Tr.calm_run (tr_web _ _)) ?_
    rintro (_ | w)
    · exact .pure' (List.sublist_append_right ..).subperm
    · refine .map (a.held N') (h w _) (.refl _) fun o => ?_
      simp only [Acct.held, after_jobs]
      obtain ⟨_ | _ | _ | _, _⟩ := o
      exacts [.refl _, held_more .., .refl _, .refl _]
  have h0 (a' : Acct (S × ℕ)) (e : a'.jobs = a.jobs) (g r door v) {p : _ → Act K _ SK _} (q : ∀ w, TrA [] (p w) Next.held) :
      Tr (a.held N') (run c d x k s₁ a' g r door v p) fun o => o.2.1.held N' := by
    rw [show a.held N' = a'.held N' by simp only [Acct.held, e]]; exact h a' g r door v q
  have ht (n r door q) : Tr (a.held N') (tests shape c d x k n s₁ (offers k a r door) r door q : Hon K _ SK _)
      fun o => o.2.1.held N' := by
    have e : (offers k a r door).jobs = a.jobs := by unfold offers; split_ifs <;> rfl
    unfold tests
    rcases n.record with _ | ⟨v, g⟩
    exacts [h0 (Acct.note _ k _) e _ _ _ _ fun _ => tr_begin shape _ _, h0 _ e _ _ _ _ fun _ => tr_begin shape _ _]
  have hi : Tr (a.held N') (pure ((none : Out), a, s₁) : Hon K _ SK _) fun o => o.2.1.held N' := .pure' (.refl _)
  unfold rest
  dsimp only
  split_ifs
  · cases e
    case named => dsimp only; split_ifs; exacts [hi, .pure' (.refl _)]
    all_goals exact hi
  cases e
  case named => exact hi
  case lose => exact .pure' (.refl _)
  case enrol => exact .elim _ hi fun _ => h0 (Acct.note a k _) rfl _ _ _ _ fun _ => tr_begin shape _ _
  case check => exact .elim _ hi fun _ => ht ..
  case change => exact .elim _ hi fun _ => .elim _ hi fun _ => ht ..
  case renew => exact .elim _ hi fun _ => .elim _ hi fun _ => h0 (Acct.note { a with renewal := none } k _) rfl _ _ _ _ fun _ => tr_renew shape _ _
  case answer g j r =>
    dsimp only at hN ⊢
    rcases e : (a.jobs g)[j]?.join with _ | job
    · exact hi
    have lt : g < N' := by omega
    have p := flatMap_set (fun j : Option (Job (S × ℕ) × Ref × Door × ℕ) => j.elim [] (·.1.held)) (a.jobs g)
      (Option.join_eq_some_iff.1 e) none
    have q := held_update lt a.jobs (a.jobs g)
    rw [update_eq_self] at q
    refine (h { a with jobs := update a.jobs g ((a.jobs g).set j none) } g _ _ _ fun _ => tr_resume r job.1).mono [] ?_
      fun _ => by simp [List.Subperm.refl]
    rw [List.append_nil]
    refine (((held_update lt a.jobs _).append_left _).trans ?_).subperm.trans q.symm.subperm
    rw [← List.append_assoc]
    exact List.Perm.append_right _ p

theorem clients_linear : (clients shape).game.Linear := fun K S SK => by
  let R (x : (ℕ → Acct S) × Shared K) (y : (ℕ → Acct ℕ) × Shared ℕ) (T : Tab K S SK) : Prop :=
    ∃ (f : ℕ → Acct (S × ℕ)) (h : Shared (In T.ks)), x = (Acct.map Prod.fst ∘ f, h.map (·.1.1)) ∧
      y = (Acct.map Prod.snd ∘ f, h.map (·.1.2)) ∧ ∀ N, ∀ l : List ℕ, l.Nodup → Own T.sts (l.flatMap fun n => (f n).held N)
  refine ⟨R, .pure ⟨fun _ => {}, {}, rfl, rfl, fun N l _ => ?_⟩, ?_, fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩
  · refine (congrArg (Own _) (List.flatMap_eq_nil_iff.2 fun _ _ => List.flatMap_eq_nil_iff.2 fun _ _ => rfl)).mpr ?_; simp [Own]
  rintro (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) _ _ T ⟨f, h, rfl, rfl, o⟩
  · simp only [Clients.game, clients, comp_apply]
    by_cases c : leakage.admits m i ((f n).book.shows m)
    swap; · erw [if_neg c, if_neg c]; exact .pure ⟨rfl, f, h, rfl, rfl, o⟩
    erw [if_pos c, if_pos c]
    have k (l : ℕ × {l : List ℕ // l.Nodup}) : Ok (fun y t => Own t (y.2.1.held l.1 ++
        (l.2.1.erase n).flatMap fun n => (f n).held l.1)) (step shape i (f n) h : Hon _ _ (In T.sks) _) T.sts := by
      obtain ⟨N', le, t⟩ := tr_step (SK := In T.sks) shape i (f n) h l.1
      refine Ok.mono' (t.out T.sts ((l.2.1.erase n).flatMap fun n => (f n).held N') (o N' (n :: l.2.1.erase n)
        (List.nodup_cons.2 ⟨l.2.2.not_mem_erase, l.2.2.erase n⟩))) fun y t z => z.sub ?_
      exact ((held_mono le _).append (List.Sublist.flatMap_right _ fun _ _ => held_mono le _)).subperm
    have : Nonempty (ℕ × {l : List ℕ // l.Nodup}) := ⟨0, [], List.nodup_nil⟩
    simp only [map_eq_pure_bind]
    refine (lin_of (nat_step (F := toReal _ _) shape i (f n) h) (nat_step (F := toNum _ _) shape i (f n) h) (Ok.all k)).bind ?_
    rintro _ _ _ ⟨p, t', rfl, rfl, rfl, o⟩
    refine .pure ⟨rfl, update f n p.2.1, p.2.2, by rw [comp_update]; rfl, by rw [comp_update]; rfl,
      fun N l hl => (o (N, ⟨l, hl⟩)).sub ?_⟩
    have : ((l.erase n).flatMap fun m => (update f n p.2.1 m).held N) = (l.erase n).flatMap fun n => (f n).held N :=
      List.flatMap_congr fun m hm => by rw [update_of_ne (hl.mem_erase_iff.1 hm).1]
    dsimp only
    rw [← this]
    by_cases x : n ∈ l
    · simpa using ((List.perm_cons_erase x).flatMap_right fun m => (update f n p.2.1 m).held N).subperm
    · rw [List.erase_of_not_mem x]; exact (List.sublist_append_right ..).subperm
  · refine .pure ⟨rfl, update f n { f n with book.told := (f n).book.told ++ [u] }, h, by rw [comp_update]; rfl,
      by rw [comp_update]; rfl, fun N l hl => (congrArg (Own _) (List.flatMap_congr fun m _ => ?_)).mpr (o N l hl)⟩
    by_cases z : m = n
    · subst z; rw [update_self]; rfl
    · rw [update_of_ne z]
  · simp only [Clients.game, clients, Functor.map_map]
    refine .validate _ _ fun r => .pure ⟨by cases r <;> rfl, f, ?_⟩
    cases r with
    | none => exact ⟨{ h with keys := h.keys.map (Prod.map id (In.up _)) }, by simp [Shared.map]; intros; rfl,
        by simp [Shared.map]; intros; rfl, o⟩
    | some k => exact ⟨{ h with keys := h.keys.map (Prod.map id (In.up _)) ++ [(x.2, In.new _ k)] },
        Prod.ext rfl (congrArg (Shared.mk _ · _ _) (by erw [List.map_append, List.map_map]; rfl)),
        Prod.ext rfl (congrArg (Shared.mk _ · _ _) (by erw [List.map_append, List.map_map]; rfl)), o⟩
  · exact .pure ⟨rfl, f, h, rfl, rfl, o⟩

theorem clients_client (i a s) : ((clients shape).step i a s).Client := by
  obtain ⟨c, d, k, e⟩ := i
  simp only [clients]
  erw [step_eq]
  refine cl_bind (by cases s.decoy; exacts [cl_ask rfl, cl_pure _]) fun x => ?_
  split_ifs
  · exact cl_pure _
  generalize ({ s with decoy := some x, count := k + 1 } : Shared ℕ) = s₁
  have h (a g r door v) {p} (h : ∀ w, ClA (p w)) : Hon.Client (run c d x k s₁ a g r door v p) := by
    refine cl_bind (ClP.bind (.check ..) fun _ => (ClP.need ..).bind fun _ => .pure' _) ?_
    rintro (_ | w)
    exacts [cl_pure _, cl_bind (h w _) fun _ => cl_pure _]
  have ht (n a r door q) : Hon.Client (tests shape c d x k n s₁ a r door q) := by
    unfold tests
    rcases n.record with _ | ⟨v, g⟩ <;> exact h _ _ _ _ _ fun _ => cl_begin shape _ _
  have el {ι β} (o : Option ι) {x : Hon ℕ ℕ ℕ β} {k} (p : x.Client) (q : ∀ i, (k i).Client) : (o.elim x k).Client := by
    cases o; exacts [p, q _]
  have hi : Hon.Client (pure ((none : Out), a, s₁)) := cl_pure _
  unfold rest
  dsimp only
  split_ifs
  · cases e
    case named => dsimp only; split_ifs <;> exact cl_pure _
    all_goals exact hi
  cases e
  case named => exact hi
  case lose => exact cl_pure _
  case enrol => exact el _ hi fun _ => h _ _ _ _ _ fun _ => cl_begin shape _ _
  case check => exact el _ hi fun _ => ht ..
  case change => exact el _ hi fun _ => el _ hi fun _ => ht ..
  case renew => exact el _ hi fun _ => el _ hi fun _ => h _ _ _ _ _ fun _ => cl_renew shape _ _
  case answer => exact el _ hi fun _ => h _ _ _ _ _ fun _ => cl_resume _ _

theorem clients_client_ask (x s) : ((clients shape).ask x s).Client := cl_bind (cl_ask rfl) fun _ => cl_pure _

end Sylvanite.Pw.Account
