import Model.AK.OneExt
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K}
  {cd : Codec} {nk cm : Nat}

theorem Ledger.isV (B : Ledger h s κ o) {i kd} (hk : kindAt (base h) i = some kd) (k : kd = .run ∨ kd = .seed ∨ kd = .tag ∨ kd = .sk) :
    ∃ v, s.name i = .val v := by
  have a : ShN kd (s.name i) := B.hf.shape i kd hk
  have : isVal (s.name i) := by rcases k with rfl | rfl | rfl | rfl <;> simpa [ShN, D.treeK] using a
  cases e : s.name i <;> rw [e] at this <;> first | exact ⟨_, rfl⟩ | exact this.elim
theorem Full1.jv (H : Full1 h s t u κ r o) {i kd} (hk : kindAt (base h) i = some kd) (k : kd = .run ∨ kd = .seed ∨ kd = .tag ∨ kd = .sk) :
    r.1.val i = boxN.jv (s.name i) := by obtain ⟨v, e⟩ := H.ledger.isV hk k; rw [H.val, e]; rfl
theorem Ledger.noCn (B : Ledger h s κ o) (n) {c} (hc : ¬ D.isCoins c) : look s.cn (n, c) = none := by
  cases e : look s.cn (n, c) with
  | none => rfl
  | some m => obtain ⟨_, _, _, _, _, _, _, y, _⟩ := B.cn n c m e; exact absurd (by rw [y]; trivial) hc
theorem Ledger.named (B : Ledger h s κ o) {i kd} (hk : kindAt (base h) i = some kd) (k : kd = .pair ∨ D.treeK kd = true) :
    (∃ v, s.name i = .val v) ∨ (Nm s (s.name i) ∧ ncls (s.name i) = some kd) := by
  have a : ShN kd (s.name i) := B.hf.shape i kd hk
  have m := nm_mem (B.hf.lt hk)
  rcases k with rfl | k
  · cases e : s.name i <;> rw [e] at a m <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨⟨.inl m, nofun⟩, rfl⟩ | simp [ShN, D.treeK, isVal, isPair] at a
  · rw [ShN, if_pos k] at a; exact .inr ⟨⟨.inl m, by rw [a.2]; nofun⟩, a.2⟩
theorem Ledger.fits (B : Ledger h s κ o) {i c} (hk : kindAt (base h) i = c.kind) (hc : c.kind ≠ none) : Fits s i c ∧ Plainly (s.name i) c := by
  cases c <;> first | exact absurd rfl hc | refine ⟨?_, id, id⟩
  all_goals first
    | (refine .inl (B.isV hk ?_); simp; done)
    | exact (B.named hk (by simp [D.treeK])).imp id fun y => ⟨y.1, y.2, id, fun z => z.elim id id, B.noCn _ id⟩
section
variable {α β : Type} {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {Ψ : β × D.KS K → Rat} {halt : NP K α}
theorem Full1.at (H : Full1 h s t u κ r o) {i c} (hf : Fits s i c ∧ Plainly (s.name i) c) (h1 : ∀ y, Ψ y ≤ 1) (hs : ∀ t u o, 1 ≤ V nk cm F halt t u o)
    {f : BSt K → Big → KP K β} {g : NSt K → Big → NP K α} (N : ∀ s' t' u' ro' o' x, Full1 h s' t' u' κ ({ r.1 with ro := ro' }, r.2) o' →
      D.V (D.kst K nk 0) (f { r.1 with ro := ro' } x) r.2 Ψ ≤ V nk cm F (g s' x) t' u' o') :
    D.V (D.kst K nk 0) (roAt r.1 (.key (r.1.val i) c) f) r.2 Ψ ≤ V nk cm F (atN halt s i c g) t u o := by
  rw [V_roL, H.val]
  exact at_sim H.core (fun _ _ => D.V_le _ _ h1) hs hf.1 hf.2 fun s' t' u' ro' o' x C E _ => N _ _ _ _ _ _ (H.ext C E)
theorem tags_sim (h1 : ∀ y, Ψ y ≤ 1) (hs : ∀ t u o, 1 ≤ V nk cm F halt t u o) (th i w) (l : List (Id × Nat))
    (hl : ∀ x ∈ l, kindAt (base h) x.2 = some .pair) : ∀ {s t u r o} {f : BSt K → List Bytes → KP K β} {g : NSt K → List Bytes → NP K α},
    Full1 h s t u κ r o → (∀ s' t' u' b o' x, Full1 h s' t' u' κ (b, r.2) o' → D.V (D.kst K nk 0) (f b x) r.2 Ψ ≤ V nk cm F (g s' x) t' u' o') →
    D.V (D.kst K nk 0) (tagsAt th i w l r.1 f) r.2 Ψ ≤ V nk cm F (tagsN halt th i w l s g) t u o := by
  induction l with
  | nil => exact fun H N => N _ _ _ _ _ _ H
  | cons x l ih =>
    exact fun H N => H.at (H.ledger.fits (c := .vtag x.1 i th w) (hl x List.mem_cons_self) nofun) h1 hs fun _ _ _ _ _ _ H' =>
      ih (fun y z => hl y (List.mem_cons_of_mem _ z)) H' fun _ _ _ _ _ _ H'' => N _ _ _ _ _ _ H''
end
variable {q : BQ K} {Φ : BAA K × D.RS K → Rat} {F : BAA K × NSt K → Tab (Slot K) → List (Slot K) → OSt K → Rat}
theorem Ctx1.won {q : BQA K} (C : Ctx1 cd h q Φ F) (s : NSt K) (t u o) : 1 ≤ V nk cm F (.ret (.halt, s)) t u o := C.halt s t u o
theorem Ctx1.le' {q : BQA K} (C : Ctx1 cd h q Φ F) (y : (BA K × BSt K) × D.KS K) : Φ (.a y.1.1, y.1.2, y.2) ≤ 1 := C.le _
theorem Ctx1.ret (C : Ctx1 cd h (.q q) Φ F) (H : Full1 h s t u κ r o) {a} (ha : D.isH a = false) (hq : ∀ c, q ≠ .ro c) :
    D.V (D.kst K nk 0) (.ret (a, r.1)) r.2 (fun y => Φ (.a y.1.1, y.1.2, y.2)) ≤ V nk cm F (.ret (.a a, s)) t u o := by
  rw [D.V_ret]; exact C.ih _ _ _ _ _ _ _ (H.same ha fun _ _ y => absurd y (hq _))
theorem Ctx1.give (C : Ctx1 cd h (.q q) Φ F) (H : Full1 h s t u κ r o) (v : Bytes) (hk : ∀ kd, q.hk = some kd → D.treeK kd = false)
    (h2 : ∀ p c, q ≠ .dec p c) : D.V (D.kst K nk 0) (r.1.give v) r.2 (fun y => Φ (.a y.1.1, y.1.2, y.2)) ≤ V nk cm F (s.give (.val v)) t u o := by
  unfold BSt.give; rw [D.V_ret, H.len]
  exact C.ih _ _ _ _ _ _ _ (H.push (q := q) (a := .h s.names.length) rfl rfl (.val v hk nofun h2) (H.core.pushOld fun y => absurd rfl y) rfl)
theorem step1_hash (x) : Step1 K (.q (.hash x)) := fun cd nk cm h Φ F s t u κ r o C H => by
  rw [RA_q]; simp only [box, boxN, D.V_coin, D.V_ret, V, von, H.τ]
  refine E_mono _ fun y => C.ih _ _ _ _ _ κ _ (Full1.same ?_ rfl nofun)
  exact ⟨{ H.core with }, { H.ledger with hot := fun n z => (H.ledger.hot n z).trans (hot_eq (s := s) (s' := { s with τ := y.2 }) rfl rfl n).symm },
    { H.drawn with
      wf := { H.drawn.wf with }, src := { H.drawn.src with }
      cold := fun n a j b c => H.drawn.cold n a j b ((cold_eq (s := s) (s' := { s with τ := y.2 }) rfl rfl j).1 c) },
    H.memo, rfl, H.vals, H.hedges, H.cnt, H.kem⟩
theorem step1_mention (y) : Step1 K (.q (.mention y)) := fun _ _ _ _ _ _ _ _ _ _ _ _ C H => by rw [RA_q]; simp only [box, boxN]; exact C.ret H rfl nofun
theorem step1_sum (a b) : Step1 K (.q (.sum a b)) := fun _ _ _ _ _ _ _ _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN, H.jv C.fair.1 (by simp)]; exact C.ret H rfl nofun
theorem look_pair {X A : Type} [DecidableEq X] {l : Table X A} {x : X} {v : A} (y : look l x = some v) : (x, v) ∈ l := by
  induction l with
  | nil => cases y
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    rw [D.look_cons] at y; split at y
    · rename_i z; cases y; exact z ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih y)
theorem step1_tell (a) : Step1 K (.q (.tell a)) := fun _ _ _ _ _ _ s _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN, H.val]; split
  · rename_i v e; rw [e]; exact C.ret H rfl nofun
  · split
    · rename_i v e; rw [← show v = _ from (H.core.lab _ (look_pair e)).1]; exact C.ret H rfl nofun
    · exact Rat.le_trans (D.V_le _ _ fun _ => C.le _) (C.cut ⟨a, rfl⟩ ..)
theorem step1_ro (c) : Step1 K (.q (.ro c)) := fun _ _ _ _ _ _ s _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN]; rw [V_roL]
  refine call_sim (X := Plainly) H.core (fun _ _ => D.V_le _ _ C.le') (C.won s) fun s' t' u' ro' o' x C' E e => ?_
  dsimp only; rw [D.V_ret]
  exact C.ih _ _ _ _ _ _ _ ((H.ext C' E).same rfl fun d z y w => by cases y; cases w; exact (C'.out (.pub d) id).symm.trans e)
theorem step1_adv (c) : Step1 K (.adv c) := fun _ _ _ _ Φ _ s _ _ _ r _ C H => by
  simp only [stepRA, boxRA, boxN, E_map]
  refine call_sim (X := Plainly) (Φ := fun x ro => Φ (.adv x r.1.vals.length, { r.1 with ro := ro, vals := r.1.vals ++ [[]] }, r.2)) H.core (fun _ _ => C.le _)
    (C.won s) fun s' t' u' ro' o' x C' E _ => ?_
  have H' := H.ext C' E
  rw [show r.1.vals.length = _ from H'.len]
  exact C.ih _ _ _ _ _ _ _ (H'.push (q := .mention fun _ => 0) (a := .h s'.names.length) rfl rfl (.val [] nofun nofun nofun) (H'.core.pushOld fun y => absurd rfl y) rfl)
theorem step1_eval (a c) : Step1 K (.q (.eval a c)) := fun _ _ _ _ _ _ s _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN]
  exact H.at (H.ledger.fits C.fair.1.1 C.fair.1.2) C.le' (C.won s) fun _ _ _ _ _ _ H' => C.ret H' rfl nofun
theorem step1_check (a c n tag) : Step1 K (.q (.check a c n tag)) := fun _ _ _ _ _ _ s _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN]
  have f := C.fair.1
  refine H.at ?_ C.le' (C.won s) fun _ _ _ _ _ _ H' => C.ret H' rfl nofun
  cases c <;> first | exact f.elim | exact H.ledger.fits f.1 nofun
theorem step1_vkey (th i w l) : Step1 K (.q (.vkey th i w l)) := fun _ _ _ _ _ _ s _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN]
  exact tags_sim C.le' (C.won s) th i w l C.fair.1.2 H fun _ _ _ _ _ _ H' => C.give H' _ (fun _ y => by cases y; rfl) nofun
theorem step1_seal (sk th i w m hs) : Step1 K (.q (.seal sk th i w m hs)) := fun _ _ _ h _ _ s _ _ _ _ _ C H => by
  rw [RA_q]; simp only [box, boxN]
  obtain ⟨⟨l, e⟩, f, _⟩ := C.fair.1
  refine H.at ⟨.inl (H.ledger.isV (kd := .sk) (by unfold kindAt; rw [e]; rfl) (by simp)), id, id⟩ C.le' (C.won s)
    fun s' _ _ _ _ _ H' => ?_
  rw [List.map_congr_left (g := fun a => boxN.jv (s'.name a)) fun a y => (f a y).elim (H'.jv · (by simp)) (H'.jv · (by simp))]
  exact C.ret H' rfl nofun
theorem step1_key (a c) (ht : ¬ treeCall c) : Step1 K (.q (.derive a c)) := fun _ _ _ h _ _ s _ _ _ r _ C H => by
  rw [RA_q]; simp only [box, boxN, if_neg ht]
  obtain ⟨x, y, mk, hk⟩ := C.fair.1
  have g : ∀ kd, (BQ.derive a c).hk = some kd → D.treeK kd = false := fun kd z => by
    cases c <;> first | exact absurd trivial ht | (cases z; done) | (cases z; rfl)
  have nc : ¬ D.isCoins c := fun z => by cases c <;> first | exact z | cases mk
  have nm : (∃ v, s.name a = .val v) ∨ (Nm s (s.name a) ∧ ncls (s.name a) = cls c) := by
    cases c <;> cases mk <;> exact H.ledger.named hk (by simp [D.treeK])
  split
  · rename_i z
    obtain ⟨n1, n2⟩ := nm.resolve_left fun ⟨v, e⟩ => z.1 (e ▸ rfl)
    have l : c.len = 64 := by cases c <;> first | rfl | exact z.2.elim False.elim False.elim
    rw [V_roL, H.val, l]
    exact head_sim (X := Plainly) (f := fun s v => s.give (.val v)) H.core n1 n2 z.2 (H.ledger.noCn _ nc) ⟨ht, nc⟩
      fun s' t' u' ro' o' x C' E _ => C.give (H.ext C' E) _ g nofun
  · rename_i z
    exact H.at ⟨nm.imp id fun w => ⟨w.1, w.2, ht, fun v => z ⟨w.1.2, v⟩, H.ledger.noCn _ nc⟩, ht, nc⟩ C.le' (C.won s)
      fun _ _ _ _ _ _ H' => C.give H' _ g nofun

end E2E.AK
