# bash mutants.sh > mutants.out : further mutants of wallet, rules, functionality and environment; each line counts the scripts whose views differ
set -eo pipefail; cd "$(dirname "$0")"; p(){ python3 environment.py "$@" | sed -u 's/ {.*//'; }
l(){ k=$1; shift; printf "$k:%s," "$@" | sed 's/,$//'; }
echo "# wallet"
p 40 each=$(l mut chgconst ckheld cknoro cktr conog conor conostr devshare etanorec etanow fillown hrole kconst knoY kone nohv nopz nothrow owconst pw.noa pw.nor rconst recconst scan.noi snom snoth thone tpnog tpnom zconst)
echo "# rules"
p 40 each=$(l pm am.nom hd.noa hd.noj jobz kx.nor mintnot noalg nohe nolam nolb nolen nozero pad.noa pad.noj rc.noa rc.noj)
echo "# functionality; environment (lucky guesses, no host tests, no strings of honest accounts)"
p 40 each=$(l var loc+locb+first loc+locb+noa),$(l opt luck luckstr nohost noint)
