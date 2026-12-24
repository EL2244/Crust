import KeyMoves.Proof.OpenDefs
import KeyMoves.Proof.StepsAll
import KeyMoves.Proof.ShiftTools

/-! # The veiled state after an act that is taken follows from the veiled state before it, the act and the logs -/
noncomputable section
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T)

/-- The veiled state with no logs. -/
def State.mute (st : State T) : State T := { st.veil with logs := {} }
namespace Run
variable (r : Run T)
def kind : Kind := match r.invite with | .setup _ kind _ => kind | _ => .whole
def salts (p : Place) : List (ℕ × Key T) := let new := r.invite.side true; (rising (new.all.erase r.me.index)).map fun u => (u, saltOf D p r.rid new u)
/-- The veiled run after an act. -/
def track (p : Place) (x : Act T) : Run T := let old := r.invite.side false; let new := r.invite.side true
  match x with
  | .hear _ _ list leaf => { r with step := 1, list, got := r.gets D p list leaf, disputed := (r.fails D p list leaf).map Prod.fst }
  | .openCoins _ _ l => { r with opened := (r.invite.side l.new, l.index) :: r.opened }
  | .takeTask _ _ t => let rid := D.H (.rid t (D.H (.heard r.invite r.list))); { r with step := 2, task := some t, rid, th := rid }
  | .send .. | .deal .. => { r with step := 3 }
  | .roots _ _ part => let y := D.forest old r.kind r.sets.1; { r with step := 4, node := r.nodeKey D y (r.came y part) (y.nodes.length + 1) }
  | .bind _ _ seeds _ => let th := D.H (.seeds r.th (listed r.sets.1 seeds))
    if r.me.new then { r with step := 4, th, row := List.replicate (new.f + 1) 0, seals := [(r.me.index, (r.salts D p).map fun y => (y.1, .honest y.2))] }
    else { r with step := 4, th }
  | .openCoin _ _ hash => let seals := listed r.sets.2 fun j => listed (new.all.erase j) (hash j); { r with step := 5, seals, th := D.H (.seals r.th seals) }
  | .combine _ _ c => { r with step := 6, coin := c.headD 0, th := D.H (.coins r.th c) }
  | .commit _ _ c row => { r with step := 7, rows := listed (least (new.f + 1) r.sets.2) row, th := D.H (.combs r.th c (listed r.sets.2 row)) }
  | .openShare .. => { r with step := 8 }
  | .echoShare _ _ c => { r with step := 9, opening := c.headD 0 }
  | .passOffset _ _ c => { r with step := 10, offset := (D.at p).glue (old.f + 1) fun h => c.getD h 0 }
  | _ => r
variable {D r}
theorem nodeKey_veil (y came m) : r.veil.nodeKey D y came m = r.nodeKey D y came m := by
  induction m with
  | zero => rfl
  | succ m ih => funext W; simp only [Run.nodeKey, ih]; rfl
theorem Rows.sides {old new} (h : r.Rows old new) : r.invite.side false = old ∧ r.invite.side true = new := by
  obtain ⟨_, _, _, _, h⟩ := h; rw [h]; exact ⟨rfl, rfl⟩
theorem setup_sides {K kind I} (h : r.invite = .setup K kind I) : r.invite.side false = K ∧ r.kind = kind := by
  simp only [Run.kind, h]; exact ⟨rfl, trivial⟩
theorem Next.veil {st p n x r'} (h : r.Next D st p n x r') : r'.veil = r.veil.track D p x := by
  cases h
  case roots K kind I part y _ i f _ =>
    obtain ⟨rfl, rfl⟩ := setup_sides i
    subst f; simp only [track, nodeKey_veil]; rfl
  case bindNew old new seeds got row _ rows me len =>
    obtain ⟨-, rfl⟩ := rows.sides
    rw [track, if_pos (show r.veil.me.new = true from me)]
    simp only [Run.veil, salts, binds, List.map_map, List.map_const', len]; rfl
  case bindOld me _ => rw [track, if_neg (show ¬ r.veil.me.new = true by simp [Run.veil, me])]; rfl
  case takeTask name => subst name; rfl
  case openCoin rows list _ _ _ => obtain ⟨-, rfl⟩ := rows.sides; subst list; rfl
  case commit rows _ _ _ _ _ => obtain ⟨-, rfl⟩ := rows.sides; rfl
  case passOffset rows _ _ _ => obtain ⟨rfl, -⟩ := rows.sides; rfl
  all_goals rfl
end Run

/-- What a place files from an answer, with no values. -/
def filedKeys (p : Place) (K : Com T) (q : Request T) (a : Answer T) : List (T.Name × Cell T × Option (Key T)) := match a.ct with
  | some ct => (if q.K = K then a.cells.filter (·.1 ∈ q.names) else []).map fun y =>
    (y.1, 0, if y.2.2.stream = .prf (ct.open p) (D.H (.saltPad q q.ct.target y.1 ct)) then y.2.2.keys.head? else none)
  | none => []
def State.onRun (b : State T) (p n : ℕ) (f : Run T → State T) : State T := ((b.place p).runs n).elim b f
def State.onSeat (b : State T) (p : ℕ) (f : Com T → ℕ → State T) : State T := (b.place p).seat.elim b fun y => f y.1 y.2
def State.noRow (b : State T) (p : Place) (x : Local T) (K : Com T) (j : ℕ) (s : Sheet T) : State T :=
  { b.put p { x with rows := x.rows ++ [(D.H (.sheet s), ⟨0, some (0, s)⟩)] } with past.stored := (p, K, j, D.H (.sheet s), s.key) :: b.past.stored }
/-- The veiled state after an act that is taken, but for the logs. -/
def track (x : Act T) (b : State T) : State T := match x with
  | .enter p K j => b.put p { b.place p with seat := some (K, j) }
  | .bear g y _ => { b with births := update b.births g (some y) }
  | .keepFirst p g => (b.births g).elim b fun y => b.put p { b.place p with firsts := update (b.place p).firsts (y.kid D g) (some (g, 0)) }
  | .publish σ G => { b with gens := update b.gens σ (some G) }
  | .takeGenesis p => (b.gens (D.home p).1).elim b fun G => if ((b.place p).firsts G.kid).isSome then b.onSeat p fun _ j =>
      { b.put p { b.place p with gen := some G, firsts := fun _ => none, rows := [(G.kid, ⟨0, none⟩)] } with
        past.stored := (p, G.first, j, G.kid, G.key) :: b.past.stored }
    else b.put p { b.place p with gen := some G, firsts := fun _ => none }
  | .invite p v new => b.onSeat p fun _ j => b.put p { (b.place p).keep ((v.peers ⟨new, j⟩).map fun l => (v.side l.new, l.index)) with
      runs := update (b.place p).runs (b.place p).count (some ((b.place p).fresh D p v ⟨new, j⟩ 0)) }
  | .hear p n .. | .takeTask p n _ | .send p n | .roots p n _ | .deal p n | .openCoin p n _ | .combine p n _ | .commit p n .. | .openShare p n
  | .echoShare p n _ | .passOffset p n _ => b.onRun p n fun r => b.putRun p n (some (r.track D p x))
  | .openCoins p n l => b.onRun p n fun r => (r.out l).elim b fun a => b.put p { b.place p with
      kept := fun K' j => ((b.place p).kept K' j).filter fun m => Key.kept p K' j m ≠ a.ct.secret
      runs := update (b.place p).runs n (some (r.track D p x)) }
  | .disclose p n | .complain p n _ => b.onRun p n fun r => { b.putRun p n none with past.opened := r.rid :: b.past.opened }
  | .accept p n list => b.onRun p n fun r => let su := D.H (.su r.rid list); let s := r.written D (r.invite.side false) r.kind
    { b.put p { b.place p with runs := update (b.place p).runs n none, setups := update (b.place p).setups su (some s) } with
      past.accepted := update b.past.accepted su (update (b.past.accepted su) r.me.index (some s)) }
  | .admit p kind L heard list => b.onSeat p fun K _ => let su := suOf D K kind L heard list; ((b.place p).setups su).elim b fun s =>
    { b.put p { b.place p with setups := update (b.place p).setups su (some { s with admitted := true }) } with past.admitted := su :: b.past.admitted }
  | .dropSetup p su => b.put p { b.place p with
      setups := update (b.place p).setups su none, works := fun kid => ((b.place p).works kid).filter (·.su ≠ su)
      salt := (b.place p).salt.filter (·.2.2 ≠ su), loads := fun name => ((b.place p).loads name).filter (·.order.su ≠ su) }
  | .bind p n .. => b.onRun p n fun r =>
    { b.putRun p n (some (r.track D p x)) with bound := b.bound ++ if r.me.new then (r.salts D p).map fun y => (y.2, 0) else [] }
  | .confirm p n => b.putRun p n none
  | .store p n offset _ => b.onRun p n fun r => (b.place p).gen.elim b fun G =>
    b.noRow D p { b.place p with runs := update (b.place p).runs n none } (r.invite.side true) r.me.index
      ⟨r.rid, r.invite.side false, r.invite.side true, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩
  | .ask p K j names => b.onSeat p fun own u => b.put p { (b.place p).keep [(K, j)] with
      asked := update (b.place p).asked (b.place p).count (some (⟨K, if K = own then u else 0, names, (p, (b.place p).count), (b.place p).toward p K j⟩, j)) }
  | .answer p q => b.onSeat p fun _ j => b.put p ((b.place p).keep (if q.Sends q.K j then [(q.K, q.asker)] else []))
  | .file p n a => b.onSeat p fun K _ => ((b.place p).asked n).elim b fun z => b.put p { b.place p with
      asked := update (b.place p).asked n none, claims := (b.place p).claims ++ a.claims.map fun y => (y.1, z.2, y.2)
      cells := fun name => update ((b.place p).cells name) z.2 (((filedKeys D p K z.1 a).lookup name).or ((b.place p).cells name z.2)) }
  | .mend p s .. => b.onSeat p fun K u => b.noRow D p (b.place p) K u s
  | .holdBare p R su shift rest _ => b.onSeat p fun K _ => (b.place p).gen.elim b fun G => b.put p { b.place p with
      works := update (b.place p).works (D.H (.bare (D.H (.genesis G)) K R su shift rest)) (some ⟨su, .shift R, shift⟩) }
  | .drawSalt p R su => b.put p { b.place p with count := (b.place p).count + 1, salt := some ((p, (b.place p).count), R, su) }
  | .sendTerm p o => b.put p { b.place p with salt := none, loads := update (b.place p).loads (D.H (.order o)) (some { order := o, wire := 0 }) }
  | .sendVerdict p name e => ((b.place p).loads name).elim b fun l =>
    b.put p { b.place p with loads := update (b.place p).loads name (some { l with last := some (D.H (.chain name e), 0) }) }
  | .testVerdict p name _ => b.put p { b.place p with loads := update (b.place p).loads name none }
  | .holdPadded p o e _ => b.put p { b.place p with
      works := update (b.place p).works (D.H (.padded (D.H (.chain (D.H (.order o)) e)))) (some ⟨o.su, .mask (D.H (.order o)), e⟩) }
  | .grow σ y => { b with chain := update b.chain σ (b.chain σ ++ [y]) }
  | .see p n => b.put p { b.place p with view := n }
  | .erase p K' .. => b.onSeat p fun K _ =>
    { b.put p { seat := (b.place p).seat, gen := (b.place p).gen, gone := true, count := (b.place p).count, view := (b.place p).view } with
      past.triggers := (K.setting, K') :: b.past.triggers }
  | .restart p => b.put p { b.place p with
      kept := fun _ _ => none, runs := fun _ => none, salt := none, loads := fun _ => none, asked := fun _ => none, cells := fun _ _ => none }
  | .lose p R => { b.put p { b.place p with rows := (b.place p).rows.filter (·.1 ≠ R), firsts := update (b.place p).firsts R none } with
      past.lost := p :: b.past.lost }
  | _ => b

end KeyMoves
