@[cases_eliminator] def Control.swap.{u} {motive : Bool → Sort u} (t : Bool) (false : motive true) (true : motive Bool.false) : motive t :=
  match t with
  | .true => false
  | .false => true
